#!/usr/bin/env python3
"""Local server for CityForge 3D.

Serves index.html and gives the page access to official open data (3D buildings, terrain).
The browser cannot load these files itself, because the download servers send no CORS headers.
Downloaded tiles are converted to a compact form and kept in .geocache/.

    python3 server.py [port]

To add a region, write a provider class like Bavaria and append it to PROVIDERS. Every provider
that covers the requested area contributes: buildings are joined, terrain gaps of one provider
are filled by the next (areas on a state border). The page falls back to OpenStreetMap and
Mapbox when none has data.
"""
import array
import gzip
import io
import json
import math
import os
import re
import ssl
import struct
import sys
import threading
import time
import urllib.error
import urllib.request
import zipfile
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(ROOT, '.geocache')
CACHE_MAX_AGE = 180 * 24 * 3600  # seconds; older tiles are downloaded again
MAX_SPAN = 0.2                   # degrees; larger requests are refused


# ---------- UTM <-> geographic (GRS80, Krueger series, sub-millimeter) ----------
A_GRS80, F_GRS80, K0 = 6378137.0, 1 / 298.257222101, 0.9996
N_ = F_GRS80 / (2 - F_GRS80)
RADIUS = A_GRS80 / (1 + N_) * (1 + N_ ** 2 / 4 + N_ ** 4 / 64)
ALPHA = (N_ / 2 - 2 * N_ ** 2 / 3 + 5 * N_ ** 3 / 16, 13 * N_ ** 2 / 48 - 3 * N_ ** 3 / 5, 61 * N_ ** 3 / 240)
BETA = (N_ / 2 - 2 * N_ ** 2 / 3 + 37 * N_ ** 3 / 96, N_ ** 2 / 48 + N_ ** 3 / 15, 17 * N_ ** 3 / 480)
DELTA = (2 * N_ - 2 * N_ ** 2 / 3 - 2 * N_ ** 3, 7 * N_ ** 2 / 3 - 8 * N_ ** 3 / 5, 56 * N_ ** 3 / 15)


def to_utm(lat, lng, zone):
    phi, lam = math.radians(lat), math.radians(lng - (zone * 6 - 183))
    c = 2 * math.sqrt(N_) / (1 + N_)
    t = math.sinh(math.atanh(math.sin(phi)) - c * math.atanh(c * math.sin(phi)))
    xi, eta = math.atan2(t, math.cos(lam)), math.atanh(math.sin(lam) / math.sqrt(1 + t * t))
    e, n = eta, xi
    for j, a in enumerate(ALPHA, 1):
        e += a * math.cos(2 * j * xi) * math.sinh(2 * j * eta)
        n += a * math.sin(2 * j * xi) * math.cosh(2 * j * eta)
    return 500000 + K0 * RADIUS * e, K0 * RADIUS * n


def from_utm(east, north, zone):
    xi0, eta0 = north / (K0 * RADIUS), (east - 500000) / (K0 * RADIUS)
    xi, eta = xi0, eta0
    for j, b in enumerate(BETA, 1):
        xi -= b * math.sin(2 * j * xi0) * math.cosh(2 * j * eta0)
        eta -= b * math.cos(2 * j * xi0) * math.sinh(2 * j * eta0)
    chi = math.asin(math.sin(xi) / math.cosh(eta))
    phi = chi + sum(d * math.sin(2 * j * chi) for j, d in enumerate(DELTA, 1))
    return math.degrees(phi), zone * 6 - 183 + math.degrees(math.atan2(math.sinh(eta), math.cos(xi)))


# ---------- tile cache ----------
# Python from python.org has no certificates on macOS until its installer script ran; use the system's list
TLS = ssl.create_default_context()
if not TLS.get_ca_certs() and os.path.exists('/etc/ssl/cert.pem'):
    TLS.load_verify_locations('/etc/ssl/cert.pem')

_locks, _locks_guard, _missing = {}, threading.Lock(), {}


def cached_tile(name, urls, convert):
    """Converted tile (bytes) from the cache or the first working URL; None if it does not exist."""
    path = os.path.join(CACHE, name)
    with _locks_guard:
        lock = _locks.setdefault(name, threading.Lock())
    with lock:  # a second request for the same tile waits instead of downloading it again
        if time.time() - _missing.get(name, 0) < 3600:
            return None
        exists = os.path.exists(path)
        if exists and time.time() - os.path.getmtime(path) < CACHE_MAX_AGE:
            with open(path, 'rb') as f:
                return f.read()
        error = None
        for url in urls:
            try:
                print('Lade', url, flush=True)
                with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'cityforge3d'}), timeout=60, context=TLS) as r:
                    data = convert(r.read())
                os.makedirs(CACHE, exist_ok=True)
                with open(path + '.tmp', 'wb') as f:
                    f.write(data)
                os.replace(path + '.tmp', path)
                return data
            except urllib.error.HTTPError as e:
                if e.code == 404:
                    _missing[name] = time.time()
                    return None
                error = e
            except Exception as e:  # network trouble or a damaged file: try the next mirror
                error = e
        if exists:  # better an old tile than none
            with open(path, 'rb') as f:
                return f.read()
        raise error


# ---------- file formats ----------
SURFACE = re.compile(r'<bldg:(Ground|Roof|Wall|Closure|OuterFloor|OuterCeiling)Surface\b(.*?)</bldg:\1Surface>', re.S)
POLYGON = re.compile(r'<gml:Polygon\b.*?</gml:Polygon>', re.S)
POSLIST = re.compile(r'<gml:posList[^>]*>([^<]+)<')
BRIDGE = re.compile(r'<bldg:function[^>]*>53')  # traffic structures; as solid blocks they would cover the road below
BUILDING_ID = re.compile(r'gml:id="([^"]+)"')


def parse_citygml_lod2(text, zone):
    """Buildings as {id, ground, verts: [[lat, lng, z]], polys: [[kind, ring, hole, ...]]}.

    kind is 'g' (ground), 'r' (roof) or 'w' (everything else); rings are vertex indices.
    """
    buildings = []
    for chunk in text.split('<bldg:Building ')[1:]:
        chunk = chunk.split('</bldg:Building>')[0]
        if BRIDGE.search(chunk):
            continue
        index, verts, polys = {}, [], []
        ground = None
        for kind, body in SURFACE.findall(chunk):
            code = {'Ground': 'g', 'Roof': 'r'}.get(kind, 'w')
            for polygon in POLYGON.findall(body):
                rings = []
                for pos in POSLIST.findall(polygon):
                    v = pos.split()
                    ring = []
                    for i in range(0, len(v) - 2, 3):
                        key = (round(float(v[i]) * 1000), round(float(v[i + 1]) * 1000), round(float(v[i + 2]) * 1000))
                        if key not in index:
                            lat, lng = from_utm(key[0] / 1000, key[1] / 1000, zone)
                            index[key] = len(verts)
                            verts.append([round(lat, 9), round(lng, 9), key[2] / 1000])
                        if not ring or ring[-1] != index[key]:
                            ring.append(index[key])
                        if code == 'g':
                            ground = key[2] / 1000 if ground is None else min(ground, key[2] / 1000)
                    if len(ring) > 1 and ring[0] == ring[-1]:
                        ring.pop()
                    if len(ring) >= 3:
                        rings.append(ring)
                if rings:
                    polys.append([code] + rings)
        if ground is not None and any(p[0] == 'r' for p in polys):
            buildings.append({'id': BUILDING_ID.search(chunk).group(1), 'ground': ground, 'verts': verts, 'polys': polys})
    return buildings


def lzw_decode(data):
    out, table, bits, size, width = bytearray(), None, 0, 0, 9
    prev = None
    for byte in data:
        bits = (bits << 8) | byte
        size += 8
        if size < width:
            continue
        size -= width
        code = bits >> size
        bits &= (1 << size) - 1
        if code == 256:
            table = [bytes((i,)) for i in range(256)] + [b'', b'']
            width, prev = 9, None
            continue
        if code == 257:
            break
        if prev is None:
            entry = table[code]
        else:
            entry = table[code] if code < len(table) else prev + prev[:1]
            table.append(prev + entry[:1])
            if len(table) >= (1 << width) - 1 and width < 12:
                width += 1
        out += entry
        prev = entry
    return bytes(out)


def undo_float_predictor(raw, width, rows, little):
    """Undo TIFF predictor 3 on float32 rows: byte differences, bytes grouped most significant first."""
    out, row_bytes = bytearray(), width * 4
    order = (3, 2, 1, 0) if little else (0, 1, 2, 3)
    for r in range(rows):
        row = bytearray(raw[r * row_bytes:(r + 1) * row_bytes])
        for i in range(1, row_bytes):
            row[i] = (row[i] + row[i - 1]) & 0xFF
        floats = bytearray(row_bytes)
        for k in range(4):
            floats[order[k]::4] = row[k * width:(k + 1) * width]
        out += floats
    return bytes(out)


def parse_geotiff_float(data):
    """float32 GeoTIFF, striped or tiled, uncompressed, LZW or Deflate, with or without float predictor.

    Returns (width, height, array of floats, row 0 = north).
    """
    e = '<' if data[:2] == b'II' else '>'
    offset = struct.unpack(e + 'I', data[4:8])[0]
    tags = {}
    for i in range(struct.unpack(e + 'H', data[offset:offset + 2])[0]):
        tag, kind, count = struct.unpack(e + 'HHI', data[offset + 2 + 12 * i:offset + 10 + 12 * i])
        if kind not in (3, 4):
            continue
        fmt, pos = e + ('H' if kind == 3 else 'I') * count, offset + 10 + 12 * i
        if struct.calcsize(fmt) > 4:
            pos = struct.unpack(e + 'I', data[pos:pos + 4])[0]
        tags[tag] = struct.unpack(fmt, data[pos:pos + struct.calcsize(fmt)])
    width, height = tags[256][0], tags[257][0]
    compression, predictor = tags[259][0], tags.get(317, (1,))[0]
    if tags[258][0] != 32 or tags[339][0] != 3 or tags.get(277, (1,))[0] != 1 \
            or compression not in (1, 5, 8, 32946) or predictor not in (1, 3):
        raise ValueError('unsupported GeoTIFF variant')
    unpack = {1: bytes, 5: lzw_decode, 8: zlib.decompress, 32946: zlib.decompress}[compression]
    little = e == '<'

    def block(o, n, w, rows):
        raw = unpack(data[o:o + n])[:w * rows * 4]
        return undo_float_predictor(raw, w, rows, little) if predictor == 3 else raw

    if 322 in tags:  # tiled
        tw, th = tags[322][0], tags[323][0]
        across = (width + tw - 1) // tw
        out = bytearray(width * height * 4)
        for t, (o, n) in enumerate(zip(tags[324], tags[325])):
            raw = block(o, n, tw, th)
            x0, y0 = (t % across) * tw, (t // across) * th
            w = min(tw, width - x0)
            for r in range(min(th, height - y0)):
                start = ((y0 + r) * width + x0) * 4
                out[start:start + w * 4] = raw[r * tw * 4:(r * tw + w) * 4]
        values = array.array('f', bytes(out))
    else:
        rows_per_strip = tags.get(278, (height,))[0]
        values = array.array('f', b''.join(block(o, n, width, min(rows_per_strip, height - k * rows_per_strip))
                                           for k, (o, n) in enumerate(zip(tags[273], tags[279]))))
    if little != (sys.byteorder == 'little'):
        values.byteswap()
    if len(values) != width * height:
        raise ValueError('damaged GeoTIFF')
    return width, height, values


# ---------- providers ----------
NO_DATA = -9999.0


class Provider:
    """Official data of one region in UTM tiles. Subclasses load the tiles (see Bavaria)."""
    zone = 32
    terrain_km = 1     # size of a terrain tile
    terrain_east0 = 0  # km; tile grid offset, e.g. 1 when tiles start at odd eastings
    has_canopy = False # whether canopy_tile delivers heights above the ground

    def covers(self, box):
        a = self.area
        return box['south'] < a['north'] and box['north'] > a['south'] and box['west'] < a['east'] and box['east'] > a['west']

    def _tiles(self, box, km, east0=0):
        pts = [to_utm(box[a], box[b], self.zone) for a in ('south', 'north') for b in ('west', 'east')]
        size = km * 1000
        for e in range(int((min(p[0] for p in pts) - east0 * 1000) // size), int((max(p[0] for p in pts) - east0 * 1000) // size) + 1):
            for n in range(int(min(p[1] for p in pts) // size), int(max(p[1] for p in pts) // size) + 1):
                yield e * km + east0, n * km

    def building_tile(self, e, n):
        """Converted tile (gzipped JSON from parse_citygml_lod2) or None."""
        raise NotImplementedError

    def terrain_tile(self, e, n):
        """Converted tile (gzipped float32, terrain_km * 1000 squared, row 0 = north) or None."""
        raise NotImplementedError

    def canopy_tile(self, e, n):
        """Like terrain_tile, but heights above the ground (nDOM); None where the region has none."""
        return None

    def grid_reader(self, load):
        """height_at(x, y) in UTM for tiles of terrain_km from load(e, n); None outside the data."""
        tiles, size = {}, self.terrain_km * 1000

        def height_at(x, y):
            col = x - self.terrain_east0 * 1000
            key = (int(col // size) * self.terrain_km + self.terrain_east0, int(y // size) * self.terrain_km)
            if key not in tiles:
                raw = load(*key)
                tiles[key] = array.array('f', gzip.decompress(raw)) if raw else None
            tile = tiles[key]
            if tile is None:
                return None
            v = tile[(size - 1 - int(y % size)) * size + int(col % size)]
            return v if v > -1000 else None
        return height_at

    def canopy(self, box, n):
        """n x n cells, rows from south to north: highest point above the ground in each cell (m)."""
        height_at = self.grid_reader(self.canopy_tile)
        # The area is small, so UTM is interpolated linearly between its corners
        sw, se = to_utm(box['south'], box['west'], self.zone), to_utm(box['south'], box['east'], self.zone)
        nw, ne = to_utm(box['north'], box['west'], self.zone), to_utm(box['north'], box['east'], self.zone)
        meters = max(math.dist(sw, se), math.dist(sw, nw)) / n
        k = max(1, min(6, round(meters)))  # samples per cell side, about one per meter
        rows, found = [], False
        for i in range(n):
            row = []
            for j in range(n):
                best = None
                for a in range(k):
                    v = (i + (a + 0.5) / k) / n
                    for b in range(k):
                        u = (j + (b + 0.5) / k) / n
                        x = (1 - v) * ((1 - u) * sw[0] + u * se[0]) + v * ((1 - u) * nw[0] + u * ne[0])
                        y = (1 - v) * ((1 - u) * sw[1] + u * se[1]) + v * ((1 - u) * nw[1] + u * ne[1])
                        h = height_at(x, y)
                        if h is not None and (best is None or h > best):
                            best = h
                if best is not None:
                    found = True
                    best = round(max(0.0, best), 1)
                row.append(best)
            rows.append(row)
        return rows if found else None

    def buildings(self, box):
        found, available = {}, False
        for e, n in self._tiles(box, self.buildings_km, self.buildings_east0):
            raw = self.building_tile(e, n)
            if raw is None:
                continue
            available = True
            for b in json.loads(gzip.decompress(raw)):
                lats, lngs = [v[0] for v in b['verts']], [v[1] for v in b['verts']]
                if max(lats) >= box['south'] and min(lats) <= box['north'] and max(lngs) >= box['west'] and min(lngs) <= box['east']:
                    found[b['id']] = b
        return list(found.values()) if available else None

    def terrain(self, box, n):
        """(n+1) x (n+1) heights, rows from south to north; None where there is no data."""
        height_at = self.grid_reader(self.terrain_tile)

        # Average a few samples per grid cell, so single ditches or walls do not cause spikes
        step = (box['north'] - box['south']) / n * 111000 / 3
        rows = []
        for i in range(n + 1):
            row = []
            for j in range(n + 1):
                x, y = to_utm(box['south'] + (box['north'] - box['south']) * i / n,
                              box['west'] + (box['east'] - box['west']) * j / n, self.zone)
                samples = [height_at(x + a * step, y + b * step) for a in (-1, 0, 1) for b in (-1, 0, 1)]
                samples = [s for s in samples if s is not None]
                row.append(round(sum(samples) / len(samples), 2) if samples else None)
            rows.append(row)
        return rows if any(v is not None for row in rows for v in row) else None


def lod2_to_cache(text_or_texts, zone):
    texts = [text_or_texts] if isinstance(text_or_texts, str) else text_or_texts
    return gzip.compress(json.dumps([b for t in texts for b in parse_citygml_lod2(t, zone)], separators=(',', ':')).encode())


class Bavaria(Provider):
    """Bayerische Vermessungsverwaltung: LoD2 buildings (2 km tiles), DGM1 terrain (1 km tiles, 1 m grid)."""
    attribution = 'Bayerische Vermessungsverwaltung – www.geodaten.bayern.de (CC BY 4.0)'
    area = {'south': 47.2, 'west': 8.9, 'north': 50.6, 'east': 13.9}
    hosts = ('https://download2.bayernwolke.de', 'https://download1.bayernwolke.de')
    buildings_km, buildings_east0 = 2, 0

    def building_tile(self, e, n):
        return cached_tile(f'by-lod2-{e}_{n}.json.gz', [f'{h}/a/lod2/citygml/{e}_{n}.gml' for h in self.hosts],
                           lambda data: lod2_to_cache(data.decode('utf-8'), self.zone))

    def terrain_tile(self, e, n):
        def convert(data):
            width, height, values = parse_geotiff_float(data)
            if (width, height) != (1000, 1000):
                raise ValueError('unexpected tile size')
            return gzip.compress(values.tobytes(), 4)

        return cached_tile(f'by-dgm1-{e}_{n}.f32.gz', [f'{h}/a/dgm/dgm1/{e}_{n}.tif' for h in self.hosts], convert)


TILE_NAME = re.compile(r'_(\d{3})_(\d{4})_1_')


class BadenWuerttemberg(Provider):
    """LGL Baden-Württemberg Open GeoData: LoD2 buildings, DGM1 terrain, nDOM1 heights above ground.

    All zipped in 2 km tiles starting at odd eastings (km) and even northings. A DGM1 or nDOM1 zip
    holds up to four 1 km files, as XYZ text (x y z per 1 m cell, centers at .5) or as GeoTIFF.
    """
    attribution = 'Datenquelle: LGL, www.lgl-bw.de (dl-de/by-2-0)'
    area = {'south': 47.5, 'west': 7.4, 'north': 49.8, 'east': 10.6}
    host = 'https://opengeodata.lgl-bw.de/data'
    buildings_km, buildings_east0 = 2, 1
    terrain_km, terrain_east0 = 2, 1
    has_canopy = True

    def building_tile(self, e, n):
        def convert(data):
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                texts = [z.read(name).decode('utf-8') for name in z.namelist() if name.lower().endswith(('.gml', '.xml'))]
            if not texts:
                raise ValueError('no CityGML in LoD2 zip')
            return lod2_to_cache(texts, self.zone)

        return cached_tile(f'bw-lod2-{e}_{n}.json.gz', [f'{self.host}/lod2/LoD2_32_{e}_{n}_2_bw.zip'], convert)

    def zipped_grid(self, name, url, e, n):
        """2 km grid tile from a zip of 1 km XYZ or GeoTIFF files, cached as gzipped float32."""
        def convert(data):
            grid = array.array('f', [NO_DATA]) * (2000 * 2000)
            e0, n0, found = e * 1000, n * 1000, False

            def put(x, y, z):
                col, row = int(x - e0), int(y - n0)
                if 0 <= col < 2000 and 0 <= row < 2000:
                    grid[(1999 - row) * 2000 + col] = z

            with zipfile.ZipFile(io.BytesIO(data)) as z:
                for member in z.namelist():
                    lower = member.lower()
                    if lower.endswith('.xyz') or lower.endswith('.txt'):
                        for line in z.read(member).splitlines():
                            try:
                                x, y, h = map(float, line.split()[:3])
                            except ValueError:  # header or empty line
                                continue
                            put(x, y, h)
                        found = True
                    elif lower.endswith(('.tif', '.tiff')):
                        match = TILE_NAME.search(member)
                        width, height, values = parse_geotiff_float(z.read(member))
                        if not match or (width, height) != (1000, 1000):
                            raise ValueError('unexpected GeoTIFF: ' + member)
                        dx, dy = int(match.group(1)) * 1000 - e0, int(match.group(2)) * 1000 - n0
                        if dx not in (0, 1000) or dy not in (0, 1000):
                            continue
                        for r in range(1000):  # GeoTIFF row 0 is the north edge, like the grid
                            start = (1000 - dy + r) * 2000 + dx
                            grid[start:start + 1000] = values[r * 1000:(r + 1) * 1000]
                        found = True
            if not found:
                raise ValueError('no grid data in ' + url)
            return gzip.compress(grid.tobytes(), 4)

        return cached_tile(name, [url], convert)

    def terrain_tile(self, e, n):
        return self.zipped_grid(f'bw-dgm1-{e}_{n}.f32.gz', f'{self.host}/dgm/dgm1_32_{e}_{n}_2_bw.zip', e, n)

    def canopy_tile(self, e, n):
        # nDOM1: surface model minus terrain, i.e. the height of trees and buildings above the ground
        return self.zipped_grid(f'bw-ndom1-{e}_{n}.f32.gz', f'{self.host}/ndom1/ndom1_32_{e}_{n}_2_bw.zip', e, n)


PROVIDERS = [Bavaria(), BadenWuerttemberg()]


def combined_buildings(box):
    """Buildings of every provider with data for the area (a border area has two)."""
    data, sources = None, []
    for provider in PROVIDERS:
        if provider.covers(box):
            found = provider.buildings(box)
            if found is not None:
                data = (data or []) + found
                sources.append(provider.attribution)
    return {'attribution': '; '.join(sources) or None, 'data': data}


def combined_terrain(box, n):
    """Terrain of the first provider with data; its gaps are filled by the next ones."""
    grid, sources = None, []
    for provider in PROVIDERS:
        if grid is not None and all(v is not None for row in grid for v in row):
            break
        if not provider.covers(box):
            continue
        found = provider.terrain(box, n)
        if found is None:
            continue
        sources.append(provider.attribution)
        grid = found if grid is None else [[a if a is not None else b for a, b in zip(r1, r2)] for r1, r2 in zip(grid, found)]
    return {'attribution': '; '.join(sources) or None, 'data': grid}


def combined_canopy(box, n):
    """Heights above the ground, where a provider has them (so far only Baden-Württemberg)."""
    grid, sources = None, []
    for provider in PROVIDERS:
        if not provider.has_canopy or not provider.covers(box):
            continue
        found = provider.canopy(box, n)
        if found is None:
            continue
        sources.append(provider.attribution)
        grid = found if grid is None else [[a if a is not None else b for a, b in zip(r1, r2)] for r1, r2 in zip(grid, found)]
    return {'attribution': '; '.join(sources) or None, 'data': grid}


# ---------- HTTP ----------
class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        url = urlparse(self.path)
        try:
            if url.path in ('/', '/index.html'):
                with open(os.path.join(ROOT, 'index.html'), 'rb') as f:
                    return self.reply(200, f.read(), 'text/html; charset=utf-8')
            if url.path in ('/api/buildings', '/api/terrain', '/api/canopy'):
                query = parse_qs(url.query)
                box = {k: float(query[k][0]) for k in ('south', 'west', 'north', 'east')}
                if not (0 < box['north'] - box['south'] < MAX_SPAN and 0 < box['east'] - box['west'] < MAX_SPAN):
                    return self.reply(400, b'invalid area', 'text/plain')
                if url.path == '/api/buildings':
                    result = combined_buildings(box)
                elif url.path == '/api/terrain':
                    n = max(8, min(256, int(query.get('n', ['128'])[0])))
                    result = combined_terrain(box, n)
                else:
                    n = max(8, min(512, int(query.get('n', ['256'])[0])))
                    result = combined_canopy(box, n)
                return self.reply(200, json.dumps(result, separators=(',', ':')).encode(), 'application/json')
            self.reply(404, b'not found', 'text/plain')
        except (KeyError, ValueError) as e:
            self.reply(400, str(e).encode(), 'text/plain')
        except Exception as e:
            print('Fehler:', e, flush=True)
            self.reply(502, str(e).encode(), 'text/plain')

    def reply(self, status, body, content_type):
        compress = len(body) > 1000 and 'gzip' in self.headers.get('Accept-Encoding', '')
        if compress:
            body = gzip.compress(body, 4)
        try:
            self.send_response(status)
            self.send_header('Content-Type', content_type)
            self.send_header('Content-Length', str(len(body)))
            self.send_header('Cache-Control', 'no-cache')
            if compress:
                self.send_header('Content-Encoding', 'gzip')
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass  # the page was closed or reloaded

    def log_message(self, *args):
        pass


if __name__ == '__main__':
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8123
    print(f'CityForge 3D: http://localhost:{port}/', flush=True)
    ThreadingHTTPServer(('127.0.0.1', port), Handler).serve_forever()
