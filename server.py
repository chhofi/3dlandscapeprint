#!/usr/bin/env python3
"""Local server for CityForge 3D.

Serves index.html and gives the page access to official open data (3D buildings, terrain).
The browser cannot load these files itself, because the download servers send no CORS headers.
Downloaded tiles are converted to a compact form and kept in .geocache/.

    python3 server.py [port]

Every German state has a provider with its best free data (DGM1 terrain on a 1 m grid, LoD2 buildings);
check_sources.py tests them all. To add a region, write a provider class like Bavaria and append it to PROVIDERS. Every provider
that covers the requested area contributes: buildings are joined, terrain gaps of one provider
are filled by the next (areas on a state border). The page falls back to OpenStreetMap and
Mapbox when none has data.
"""
import array
import base64
import gzip
import io
import itertools
import json
import math
import os
import re
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import zipfile
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import urllib.parse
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
if sys.platform == 'darwin':  # /etc/ssl/cert.pem lacks newer roots (e.g. Sectigo R46, used by geobasis-rlp.de)
    try:
        TLS.load_verify_locations(cadata=subprocess.run(
            ['security', 'find-certificate', '-a', '-p', '/System/Library/Keychains/SystemRootCertificates.keychain'],
            capture_output=True, text=True, timeout=30).stdout)
    except Exception:
        pass

_locks, _locks_guard, _missing = {}, threading.Lock(), {}
USER_AGENT = 'cityforge3d'


class Missing(Exception):
    """The server has no such file (some answer with HTTP 200 and an HTML page instead of 404)."""


def fetch(url, headers=None, timeout=300):
    request = urllib.request.Request(url, headers={'User-Agent': USER_AGENT, **(headers or {})})
    with urllib.request.urlopen(request, timeout=timeout, context=TLS) as r:
        return r.read()


def cached_tile(name, urls, convert):
    """Converted tile (bytes) from the cache or the first working URL; None if it does not exist.

    urls is a list, or a function that returns one (for sources that need a lookup first).
    convert gets the downloaded bytes; it raises Missing when they are an error page.
    """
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
        try:
            urls = urls() if callable(urls) else urls
        except Exception as e:
            urls, error = [], e
        if not urls and error is None:  # the lookup found no file for this tile
            _missing[name] = time.time()
            return None
        for url in urls:
            try:
                print('Lade', url if isinstance(url, str) else name, flush=True)
                data = convert(fetch(url) if isinstance(url, str) else url())
                os.makedirs(CACHE, exist_ok=True)
                with open(path + '.tmp', 'wb') as f:
                    f.write(data)
                os.replace(path + '.tmp', path)
                return data
            except (Missing, KeyError):
                _missing[name] = time.time()
                return None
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


def cached_json(name, build, max_age=30 * 24 * 3600):
    """Small lookup tables (file lists, zip contents) built by build() and kept for max_age seconds."""
    path = os.path.join(CACHE, name)
    with _locks_guard:
        lock = _locks.setdefault(name, threading.Lock())
    with lock:
        if os.path.exists(path) and time.time() - os.path.getmtime(path) < max_age:
            with open(path) as f:
                return json.load(f)
        try:
            value = build()
        except Exception:
            if os.path.exists(path):
                with open(path) as f:
                    return json.load(f)
            raise
        if not value:  # an empty table means the listing changed or failed: build it again next time
            return value
        os.makedirs(CACHE, exist_ok=True)
        with open(path + '.tmp', 'w') as f:
            json.dump(value, f)
        os.replace(path + '.tmp', path)
        return value


class RangeFile(io.RawIOBase):
    """Read-only file over HTTP range requests, so single files can be taken out of zips of many GB."""
    BLOCK = 1 << 16

    def __init__(self, url, start=0, size=None):
        self.url, self.start, self.pos, self.buffer = url, start, 0, (0, b'')
        if size is None:
            request = urllib.request.Request(url, headers={'User-Agent': USER_AGENT, 'Range': 'bytes=0-0'})
            with urllib.request.urlopen(request, timeout=60, context=TLS) as r:
                total = r.headers.get('Content-Range', '').rpartition('/')[2]
                if r.status != 206 or not total.isdigit():
                    raise ValueError('server does not support range requests: ' + url)
            size = int(total) - start
        self.size = size

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.pos

    def seek(self, offset, whence=0):
        self.pos = {0: 0, 1: self.pos, 2: self.size}[whence] + offset
        return self.pos

    def _get(self, a, b):
        data = fetch(self.url, {'Range': f'bytes={self.start + a}-{self.start + b - 1}'})
        if len(data) != b - a:
            raise ValueError('short range answer from ' + self.url)
        return data

    def read(self, n=-1):
        end = self.size if n is None or n < 0 else min(self.size, self.pos + n)
        if end <= self.pos:
            return b''
        b0, data = self.buffer
        if not (b0 <= self.pos and end <= b0 + len(data)):
            if end - self.pos >= self.BLOCK:  # large reads go straight through
                out = self._get(self.pos, end)
                self.pos = end
                return out
            b0 = self.pos
            data = self._get(b0, min(self.size, b0 + self.BLOCK))
            self.buffer = (b0, data)
        out = data[self.pos - b0:end - b0]
        self.pos = end
        return out

    def readinto(self, b):
        data = self.read(len(b))
        b[:len(data)] = data
        return len(data)


_zips, _zips_guard = {}, threading.Lock()


def remote_zip(url):
    """zipfile.ZipFile over HTTP; only the directory at the end of the zip is downloaded to open it."""
    with _zips_guard:
        z = _zips.get(url)
    if z is None:
        z = zipfile.ZipFile(RangeFile(url))
        with _zips_guard:
            _zips[url] = z
    return z


def stored_member(url, z, name):
    """RangeFile for an uncompressed zip member, e.g. a zip inside a zip, without downloading it."""
    info = z.getinfo(name)
    if info.compress_type != zipfile.ZIP_STORED:
        raise ValueError('member is compressed: ' + name)
    header = RangeFile(url, info.header_offset, 30).read(30)
    if header[:4] != b'PK\x03\x04':
        raise ValueError('bad local zip header')
    name_len, extra_len = struct.unpack('<HH', header[26:30])
    return RangeFile(url, info.header_offset + 30 + name_len + extra_len, info.file_size)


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
            or compression not in (1, 5, 8, 32946) or predictor not in (1, 2, 3):
        raise ValueError('unsupported GeoTIFF variant')
    unpack = {1: bytes, 5: lzw_decode, 8: zlib.decompress, 32946: zlib.decompress}[compression]
    little = e == '<'

    def block(o, n, w, rows):
        raw = unpack(data[o:o + n])[:w * rows * 4]
        if predictor == 3:
            return undo_float_predictor(raw, w, rows, little)
        if predictor == 2:  # differences of the 32-bit words along each row
            words = array.array('I', raw)
            if little != (sys.byteorder == 'little'):
                words.byteswap()
            out = array.array('I')
            for r in range(rows):
                out.extend(itertools.accumulate(words[r * w:(r + 1) * w], lambda a, b: (a + b) & 0xFFFFFFFF))
            if little != (sys.byteorder == 'little'):
                out.byteswap()
            return out.tobytes()
        return raw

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


# ---------- helpers for the other states ----------
TIFF_MAGIC = (b'II*\x00', b'MM\x00*')


def tif_grid(data, km):
    """Gzipped float32 grid from a GeoTIFF that covers exactly one tile of km."""
    if data[:4] not in TIFF_MAGIC:
        raise Missing()
    width, height, values = parse_geotiff_float(data)
    if (width, height) != (km * 1000, km * 1000):
        raise ValueError(f'unexpected GeoTIFF size {width}x{height}')
    return gzip.compress(values.tobytes(), 4)


def xyz_grid(text, e, n, km):
    """Gzipped float32 grid from XYZ text (x y z per 1 m cell; corner or center coordinates, any order)."""
    size = km * 1000
    grid = array.array('f', [NO_DATA]) * (size * size)
    e0, n0, found = e * 1000, n * 1000, False
    for line in text.splitlines():
        parts = line.split()
        try:
            x, y, h = float(parts[0]), float(parts[1]), float(parts[2])
        except (ValueError, IndexError):  # header or empty line
            continue
        if x > 10000000:  # easting with the zone number in front (Bremerhaven: 32472000.5)
            x -= 32000000
        col, row = int(x - e0), int(y - n0)
        if 0 <= col < size and 0 <= row < size:
            grid[(size - 1 - row) * size + col] = h
            found = True
    if not found:
        raise ValueError('no heights for this tile in XYZ file')
    return gzip.compress(grid.tobytes(), 4)


def unzip_first(data, suffixes):
    """Bytes of the first member of a zip whose name ends with one of suffixes."""
    if data[:2] != b'PK':
        raise Missing()
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for name in z.namelist():
            if name.lower().endswith(suffixes):
                return z.read(name)
    raise ValueError('nothing usable in zip')


def citygml(data, zone):
    """Cached building tile from CityGML bytes, or Missing when the server sent something else."""
    head = data[:2000]
    if b'<' not in head[:200] or (b'CityModel' not in head and b'citygml' not in head.lower()):
        raise Missing()
    return lod2_to_cache(data.decode('utf-8', 'replace'), zone)


def newest_files(text, pattern):
    """{'E_N': file name} from a listing; pattern has groups for E and N. Later names (years) win."""
    found = {}
    for m in re.finditer(pattern, text):
        key = f'{int(m.group(1))}_{int(m.group(2))}'
        if key not in found or m.group(0) > found[key]:
            found[key] = m.group(0)
    return found


def zip_index(zips, pattern, resolve=lambda path: path):
    """{'E_N': [zip, member]} from the directories of remote zips; pattern has groups for E and N.

    zips are URLs, or paths that resolve() turns into URLs (when the URL contains a token or date).
    """
    found = {}
    for path in zips:
        for name in remote_zip(resolve(path)).namelist():
            m = re.search(pattern, name.rsplit('/', 1)[-1], re.I)
            if m:
                key = f'{int(m.group(1))}_{int(m.group(2))}'
                if key not in found or name > found[key][1]:
                    found[key] = [path, name]
    return found


class TileProvider(Provider):
    """A state whose tiles are fetched one by one. Subclasses give terrain_urls / building_urls
    (each a list of URLs, or a function returning one) and how a download becomes a tile."""
    terrain_format = 'tif'   # 'tif', 'zip-tif', 'zip-xyz'
    buildings_format = 'gml' # 'gml', 'zip-gml'
    key = ''

    def terrain_urls(self, e, n):
        raise NotImplementedError

    def building_urls(self, e, n):
        raise NotImplementedError

    def convert_terrain(self, data, e, n):
        km = self.terrain_km
        if self.terrain_format == 'tif':
            return tif_grid(data, km)
        if self.terrain_format == 'zip-tif':
            return tif_grid(unzip_first(data, ('.tif', '.tiff')), km)
        return xyz_grid(unzip_first(data, ('.xyz', '.txt')).decode('ascii', 'replace'), e, n, km)

    def convert_buildings(self, data):
        if self.buildings_format == 'zip-gml':
            data = unzip_first(data, ('.gml', '.xml'))
        return citygml(data, self.zone)

    def terrain_tile(self, e, n):
        return cached_tile(f'{self.key}-dgm1-{e}_{n}.f32.gz', lambda: self.terrain_urls(e, n),
                           lambda data: self.convert_terrain(data, e, n))

    def building_tile(self, e, n):
        return cached_tile(f'{self.key}-lod2-{e}_{n}.json.gz', lambda: self.building_urls(e, n), self.convert_buildings)


class NorthRhineWestphalia(TileProvider):
    """Geobasis NRW: DGM1 GeoTIFF and LoD2 CityGML in 1 km tiles; the DGM file names carry the year."""
    attribution = 'Geobasis NRW (dl-de/zero-2-0)'
    area = {'south': 50.3, 'west': 5.85, 'north': 52.55, 'east': 9.47}
    key, buildings_km, buildings_east0 = 'nw', 1, 0
    base = 'https://www.opengeodata.nrw.de/produkte/geobasis'

    def terrain_urls(self, e, n):
        url = f'{self.base}/hm/dgm1_tiff/dgm1_tiff/'
        files = cached_json('nw-dgm1-index.json', lambda: newest_files(
            fetch(url + 'index.json').decode(), r'dgm1_32_(\d+)_(\d+)_1_nw_\d{4}\.tif'))
        return [url + files[f'{e}_{n}']] if f'{e}_{n}' in files else []

    def building_urls(self, e, n):
        return [f'{self.base}/3dg/lod2_gml/lod2_gml/LoD2_32_{e}_{n}_1_NW.gml']


class Brandenburg(TileProvider):
    """LGB Brandenburg: zipped DGM1 GeoTIFF and LoD2 CityGML, 1 km tiles, UTM zone 33."""
    attribution = '© GeoBasis-DE/LGB (dl-de/by-2-0)'
    area = {'south': 51.36, 'west': 11.26, 'north': 53.56, 'east': 14.77}
    zone, key, buildings_km, buildings_east0 = 33, 'bb', 1, 0
    terrain_format, buildings_format = 'zip-tif', 'zip-gml'
    base = 'https://data.geobasis-bb.de/geobasis/daten'

    def terrain_urls(self, e, n):
        return [f'{self.base}/dgm/tif/dgm_33{e}-{n}.zip']

    def building_urls(self, e, n):
        return [f'{self.base}/3d_gebaeude/lod2_gml/lod2_33{e}-{n}.zip']


class Berlin(TileProvider):
    """Berlin: DGM1 as zipped XYZ in 2 km tiles, LoD2 zipped in 1 km tiles, UTM zone 33."""
    attribution = 'Geoportal Berlin (dl-de/zero-2-0)'
    area = {'south': 52.33, 'west': 13.08, 'north': 52.68, 'east': 13.77}
    zone, key, buildings_km, buildings_east0 = 33, 'be', 1, 0
    terrain_km, terrain_format, buildings_format = 2, 'zip-xyz', 'zip-gml'

    def terrain_urls(self, e, n):
        return [f'https://gdi.berlin.de/data/dgm1/atom/DGM1_{e}_{n}.zip']

    def building_urls(self, e, n):
        return [f'https://gdi.berlin.de/data/a_lod2/atom/LoD2_{e}_{n}.zip']


class MecklenburgVorpommern(TileProvider):
    """GeoBasis-DE/M-V: DGM1 GeoTIFF and zipped LoD2, 2 km tiles, UTM zone 33."""
    attribution = '© GeoBasis-DE/M-V (CC BY 4.0)'
    area = {'south': 53.11, 'west': 10.59, 'north': 54.69, 'east': 14.42}
    zone, key, buildings_km, buildings_east0, terrain_km = 33, 'mv', 2, 0, 2
    buildings_format = 'zip-gml'
    base = 'https://www.geodaten-mv.de/dienste'

    def terrain_urls(self, e, n):
        # index=4 is the float GeoTIFF; index=0 would be a colored picture of the same tile
        return [f'{self.base}/dgm_download?index=4&dataset=ca268792-s2q1-4a39-b34c-9ec5bf9a4469&file=dgm1_33_{e}_{n}_2_gtiff.tif']

    def building_urls(self, e, n):
        return [f'{self.base}/gebaeude_download?index=0&dataset=8397b554-5cb9-4274-8be8-c20490d9a6e8&file=lod2_33_{e}_{n}_2_gml.zip']


class LowerSaxony(TileProvider):
    """LGLN Niedersachsen: DGM1 GeoTIFF found through a STAC search (folder and year vary), LoD2 1 km tiles."""
    attribution = '© LGLN (CC BY 4.0)'
    area = {'south': 51.29, 'west': 6.65, 'north': 53.9, 'east': 11.6}
    key, buildings_km, buildings_east0 = 'ni', 1, 0

    def terrain_urls(self, e, n):
        lat, lng = from_utm(e * 1000 + 500, n * 1000 + 500, self.zone)
        query = f'collections=dgm1&limit=50&bbox={lng - 0.001},{lat - 0.001},{lng + 0.001},{lat + 0.001}'
        result = json.loads(fetch('https://dgm.stac.lgln.niedersachsen.de/search?' + query, timeout=60))
        found = []
        for feature in result.get('features', []):
            href = (feature.get('assets', {}).get('dgm1-tif') or {}).get('href', '')
            if f'dgm1_32_{e}_{n}_1_ni_' in href:  # the same tile may exist from several flights
                found.append((feature.get('properties', {}).get('datetime') or '', href))
        return [max(found)[1]] if found else []

    def building_urls(self, e, n):
        return [f'https://lod2.s3.eu-de.cloud-object-storage.appdomain.cloud/LoD2_32_{e}_{n}_1_ni.gml']


class RhinelandPalatinate(TileProvider):
    """LVermGeo Rheinland-Pfalz: DGM1 GeoTIFF in 1 km tiles (year in the name), LoD2 in 2 km tiles."""
    attribution = '© GeoBasis-DE / LVermGeoRP (dl-de/by-2-0), www.lvermgeo.rlp.de [Daten bearbeitet]'
    area = {'south': 48.96, 'west': 6.11, 'north': 50.95, 'east': 8.51}
    key, buildings_km, buildings_east0 = 'rp', 2, 0
    base = 'https://www.geobasis-rlp.de/data'

    def terrain_urls(self, e, n):
        url = f'{self.base}/dgm1/current/tif/'
        files = cached_json('rp-dgm1-index.json', lambda: newest_files(
            fetch(url).decode('utf-8', 'replace'), r'dgm1_32_(\d+)_(\d+)_1_rp_\d{4}\.tif'))
        return [url + files[f'{e}_{n}']] if f'{e}_{n}' in files else []

    def building_urls(self, e, n):
        return [f'{self.base}/geb3dlo/current/gml/LoD2_32_{e}_{n}_2_RP.gml']


class Saxony(TileProvider):
    """GeoSN Sachsen: zipped DGM1 GeoTIFF and LoD2, 2 km tiles, UTM zone 33.

    The files sit in public cloud shares; when a share id changes, take the new one from
    https://www.geodaten.sachsen.de/batch-download-4719.html (products DGM1_TIFF_2km, LoD2_CityGML).
    """
    attribution = 'Quelle: GeoSN (dl-de/by-2-0)'
    area = {'south': 50.17, 'west': 11.87, 'north': 51.69, 'east': 15.04}
    zone, key, buildings_km, buildings_east0, terrain_km = 33, 'sn', 2, 0, 2
    terrain_format, buildings_format = 'zip-tif', 'zip-gml'
    base = 'https://geocloud.landesvermessung.sachsen.de/public.php/dav/files'

    def terrain_urls(self, e, n):
        return [f'{self.base}/JCcXyifaNdLDnxZ/dgm1_33{e}_{n}_2_sn_tiff.zip']

    def building_urls(self, e, n):
        return [f'{self.base}/AyJqXpJAZJXomCb/lod2_33{e}_{n}_2_sn_citygml.zip']


class SchleswigHolstein(TileProvider):
    """LVermGeo SH: DGM1 GeoTIFF (year in the name, from the Atom feed), LoD2 CityGML, 1 km tiles."""
    attribution = '© GeoBasis-DE/LVermGeo SH (CC BY 4.0, Quelle verändert)'
    area = {'south': 53.36, 'west': 7.86, 'north': 55.06, 'east': 11.32}
    key, buildings_km, buildings_east0 = 'sh', 1, 0

    def terrain_urls(self, e, n):
        # The feed names each tile (dgm1_32_E_N_1_sh_YEAR) without a link; the file is data/{name}.tif
        url = 'https://service.gdi-sh.de/INSPIRE_Atom/EL/'
        files = cached_json('sh-dgm1-tiles.json', lambda: newest_files(
            fetch(url + 'SH_INSPIREDOWNLOAD_AII_EL_DGM1.xml').decode('utf-8', 'replace'), r'dgm1_32_(\d+)_(\d+)_1_sh_\d{4}'))
        return [url + 'data/' + files[f'{e}_{n}'] + '.tif'] if f'{e}_{n}' in files else []

    def building_urls(self, e, n):
        # A missing tile comes back as a short HTML page with status 200; citygml() notices it
        return [f'https://geodaten.schleswig-holstein.de/gaialight-sh/_apps/dladownload/massen.php'
                f'?file=LoD2_32_{e}_{n}_1_SH.xml&id=4&live=2024&km=32{e // 10}0_{n // 10}0']


class Thuringia(TileProvider):
    """GDI-Th Thüringen: zipped DGM1 (1 km) and LoD2 (2 km). Not yet verified: the state server was
    in maintenance when this was written. Terrain falls back to hoehendaten.de, which passes on the
    same official tiles."""
    attribution = '© GDI-Th (CC BY 4.0)'
    area = {'south': 50.2, 'west': 9.87, 'north': 51.65, 'east': 12.65}
    key, buildings_km, buildings_east0 = 'th', 2, 0
    buildings_format = 'zip-gml'
    base = 'https://geoportal.geoportal-th.de'

    def terrain_urls(self, e, n):
        return [f'{self.base}/hoehendaten/DGM/dgm_2020-2025/dgm1_32_{e}_{n}_1_th_2020-2025.zip',
                f'{self.base}/hoehendaten/DGM/dgm_2014-2019/dgm1_32_{e}_{n}_1_th_2014-2019.zip',
                lambda: self.hoehendaten(e, n)]

    def convert_terrain(self, data, e, n):
        if data[:2] == b'PK':
            return tif_grid(unzip_first(data, ('.tif', '.tiff')), 1)
        if data[:4] in TIFF_MAGIC:
            return tif_grid(data, 1)
        raise ValueError('no terrain in answer')  # the maintenance page: try the next source

    def hoehendaten(self, e, n):
        body = json.dumps({'Type': 'RawTIFRequest', 'ID': 't', 'Attributes': {
            'Zone': self.zone, 'Easting': e * 1000 + 500, 'Northing': n * 1000 + 500}}).encode()
        request = urllib.request.Request('https://api.hoehendaten.de:14444/v1/rawtif', data=body, headers={
            'User-Agent': USER_AGENT, 'Content-Type': 'application/json', 'Accept': 'application/json',
            'Accept-Encoding': 'gzip'})
        with urllib.request.urlopen(request, timeout=120, context=TLS) as r:
            raw = r.read()
            if r.headers.get('Content-Encoding') == 'gzip':
                raw = gzip.decompress(raw)
        tifs = json.loads(raw).get('Attributes', {}).get('RawTIFs') or []
        if not tifs:
            raise Missing()
        return base64.b64decode(tifs[0]['Data'])

    def building_urls(self, e, n):
        return [f'{self.base}/3dgebaeude/LoD2/LoD2_32_{e}_{n}_2_TH.zip']


class ZipProvider(TileProvider):
    """A state that only offers large zips (per county or for the whole state). Single tiles are read
    out of them with HTTP range requests; which zip holds which tile comes from the zip directories."""
    terrain_pattern = buildings_pattern = None  # regex on member names, groups E and N

    def terrain_zips(self):
        return []

    def building_zips(self):
        return []

    def member(self, kind, e, n):
        zips, pattern = (self.terrain_zips, self.terrain_pattern) if kind == 'dgm1' else (self.building_zips, self.buildings_pattern)
        index = cached_json(f'{self.key}-{kind}-zipindex.json', lambda: zip_index(zips(), pattern, self.resolve))
        entry = index.get(f'{e}_{n}')
        if not entry:
            return []
        return [lambda: remote_zip(self.resolve(entry[0])).read(entry[1])]

    def resolve(self, url):
        return url

    def terrain_urls(self, e, n):
        return self.member('dgm1', e, n)

    def building_urls(self, e, n):
        return self.member('lod2', e, n)


class SaxonyAnhalt(ZipProvider):
    """LVermGeo Sachsen-Anhalt: four state-wide zips each for DGM1 (2 km GeoTIFF) and LoD2 (2 km)."""
    attribution = '© GeoBasis-DE / LVermGeo ST (dl-de/by-2-0)'
    area = {'south': 50.94, 'west': 10.56, 'north': 53.05, 'east': 13.19}
    key, buildings_km, buildings_east0, terrain_km = 'st', 2, 0, 2
    base = 'https://www.geodatenportal.sachsen-anhalt.de/gfds_webshare/download/LVermGeo/Geodatenportal/Online-Bereitstellung-LVermGeo'
    terrain_pattern = r'^dgm1_32_(\d+)_(\d+)_2_st_\d{4}\.tif$'
    buildings_pattern = r'^LoD2_32_(\d+)_(\d+)_2_ST\.gml$'

    def terrain_zips(self):
        return [f'{self.base}/DGM/DGM1_{i}.zip' for i in range(1, 5)]

    def building_zips(self):
        return [f'{self.base}/3D/LoD2-{i}.zip' for i in range(1, 5)]


class Saarland(ZipProvider):
    """LVGL Saarland: one zip per county for DGM1 GeoTIFF and LoD2, 1 km tiles, in a public cloud share."""
    attribution = '© GeoBasis DE/LVGL-SL (dl-de/by-2-0)'
    area = {'south': 49.11, 'west': 6.35, 'north': 49.64, 'east': 7.41}
    key, buildings_km, buildings_east0 = 'sl', 1, 0
    counties = ('MZG', 'SPK', 'SB', 'SLS', 'NK', 'WND')
    terrain_pattern = r'^dgm1_32_(\d+)_(\d+)_1_SL_\d{4}\.tif$'
    buildings_pattern = r'^LoD2_32_(\d+)_(\d+)_1_SL\.gml$'
    _token = (0, None)

    def resolve(self, path):
        # The share link redirects to the current share token
        if time.time() - self._token[0] > 3600:
            # Read the token from the first redirect: it points to http://, which bounces to the shop's home page
            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, *args):
                    return None
            opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=TLS), NoRedirect)
            request = urllib.request.Request('https://www.shop.lvgl.saarland.de/cloud/freiegeobasisdaten', headers={'User-Agent': USER_AGENT})
            try:
                with opener.open(request, timeout=60) as r:
                    location = r.geturl()
            except urllib.error.HTTPError as e:
                location = e.headers.get('Location', '')
            token = re.search(r'/s/([A-Za-z0-9]+)', location).group(1)
            Saarland._token = (time.time(), token)
        return f'https://www.shop.lvgl.saarland.de/cloud/public.php/dav/files/{self._token[1]}/{path}'

    def terrain_zips(self):
        return [f'OD_DGM1_2025_tif_LK/DGM1_tif_{k}_EPSG-25832_Entstehung-2025.zip' for k in self.counties]

    def building_zips(self):
        return [f'OD_Geb%C3%A4udemodelle_LoD2_gml_LK/{k}_LOD2BWK_gml.zip' for k in self.counties]


class Hamburg(ZipProvider):
    """LGV Hamburg: state-wide zips with DGM1 GeoTIFF (2022) and LoD2 (2026), 1 km tiles.

    The newer DGM1 zip (2026) wraps a compressed zip, which cannot be read in parts.
    """
    attribution = 'Freie und Hansestadt Hamburg, LGV (dl-de/by-2-0)'
    area = {'south': 53.39, 'west': 8.4, 'north': 53.97, 'east': 10.33}
    key, buildings_km, buildings_east0 = 'hh', 1, 0
    terrain_pattern = r'^dgm1_32_(\d+)_(\d+)_1_hh_\d{4}\.tif$'
    buildings_pattern = r'^LoD2_32_(\d+)_(\d+)_1_HH\.gml$'

    def terrain_zips(self):
        return ['https://daten-hamburg.de/opendata/fernerkundung_hoehenmodelle/dgm/dgm1_hh_2022-04-30.zip']

    def building_zips(self):
        return ['https://daten-hamburg.de/opendata/3d_stadtmodell_lod2/LoD2-DE_HH_2026-04-28.zip']


class Bremen(ZipProvider):
    """GeoInformation Bremen: DGM1 as XYZ in city-wide zips (Bremen, Bremerhaven), 1 km tiles; LoD2 in
    2 km tiles inside an uncompressed zip inside a zip."""
    attribution = 'Landesamt GeoInformation Bremen (CC BY 4.0)'
    area = {'south': 53.0, 'west': 8.48, 'north': 53.61, 'east': 8.99}
    key, buildings_km, buildings_east0 = 'hb', 2, 0
    terrain_format = 'xyz'
    terrain_pattern = r'^dgm1_32(\d{3})_+(\d{4})_1_hb\.xyz$'
    buildings_pattern = r'^LoD2_32_(\d+)_(\d+)_2_HB\.gml$'
    base = 'https://gdi2.geo.bremen.de/inspire/download'

    def terrain_zips(self):
        return [f'{self.base}/DGM/data/Gitternetz_DGM1_2017_HB_ASCII_XYZ.zip',
                f'{self.base}/DGM/data/Gitternetz_DGM1_2015_BHV_ASCII_XYZ.zip']

    def convert_terrain(self, data, e, n):
        return xyz_grid(data.decode('ascii', 'replace'), e, n, 1)

    def inner(self, outer_url):
        outer = remote_zip(outer_url)
        name = next(m for m in outer.namelist() if m.lower().endswith('.zip'))
        key = outer_url + '#' + name
        with _zips_guard:
            z = _zips.get(key)
        if z is None:
            z = zipfile.ZipFile(stored_member(outer_url, outer, name))
            with _zips_guard:
                _zips[key] = z
        return z

    def member(self, kind, e, n):
        if kind == 'dgm1':
            return super().member(kind, e, n)

        def build():
            found = {}
            for outer in (f'{self.base}/LoD/data/LOD2_CITYGML_HB.zip', f'{self.base}/LoD/data/LOD2_CITYGML_BHV.zip'):
                for name in self.inner(outer).namelist():
                    m = re.search(self.buildings_pattern, name.rsplit('/', 1)[-1])
                    if m:
                        found[f'{int(m.group(1))}_{int(m.group(2))}'] = [outer, name]
            return found

        entry = cached_json('hb-lod2-zipindex.json', build).get(f'{e}_{n}')
        if not entry:
            return []
        return [lambda: self.inner(entry[0]).read(entry[1])]


class Hesse(ZipProvider):
    """HVBG Hessen: one zip per municipality, DGM1 as 1 km GeoTIFF tiles, LoD2 as one CityGML per zip.

    The download center lists the zips; their links carry the current date. The first request in
    Hessen reads the directories of all zips (a few minutes), afterwards they are cached.
    """
    attribution = '© HVBG (Daten bearbeitet)'
    area = {'south': 49.39, 'west': 7.77, 'north': 51.66, 'east': 10.24}
    key = 'he'
    buildings_km, buildings_east0 = 1, 0
    terrain_pattern = r'^DGM1_32_(\d+)_(\d+)_1_he\.tif$'
    api = 'https://gds.hessen.de/INTERSHOP/rest/WFS/HLBG-Geodaten-Site/-/downloadcenter?path='
    roots = {'dgm1': '3D-Daten/Digitales Geländemodell (DGM1)',
             'lod2': '3D-Daten/3D-Gebäudemodelle/3D-Gebäudemodelle LoD2'}
    _dates = {}

    def listing(self, path):
        """(downloads [(uri path without date, date)], sub folders) of a download center folder."""
        files, folders, page = [], [], 1
        while True:
            data = json.loads(fetch(self.api + urllib.parse.quote(path) + (f'&page={page}' if page > 1 else ''), timeout=60))
            if page == 1:
                for item in data.get('navigation') or []:
                    name = item.get('name') if isinstance(item, dict) else item
                    if name:
                        folders.append(name if '/' in name else path + '/' + name)
            downloads = (data.get('searchresult') or {}).get('downloads') or []
            for d in downloads:
                uri = urllib.parse.unquote((d.get('downloadLink') or {}).get('uri') or '')
                m = re.match(r'.*?/downloadcenter/(\d{8})/(.*)$', uri)
                if m:
                    files.append((m.group(2), m.group(1)))
            if len(downloads) < 20 or page > 50:
                return files, folders
            page += 1

    def walk(self, root):
        files, todo, seen = [], [root], set()
        while todo:
            path = todo.pop()
            if path in seen:
                continue
            seen.add(path)
            found, folders = self.listing(path)
            files += [f for f, _ in found]
            if found:
                Hesse._dates[path] = (time.time(), found[0][1])
            todo += folders
        return files

    def resolve(self, path):
        folder = path.rsplit('/', 1)[0]
        stamp, date = self._dates.get(folder, (0, None))
        if time.time() - stamp > 3600:
            found, _ = self.listing(folder)
            date = found[0][1] if found else time.strftime('%Y%m%d')
            Hesse._dates[folder] = (time.time(), date)
        return 'https://gds.hessen.de/downloadcenter/' + date + '/' + urllib.parse.quote(path)

    def parallel(self, items, work):
        results, lock = [], threading.Lock()
        items = list(items)

        def run():
            while True:
                with lock:
                    if not items:
                        return
                    item = items.pop()
                try:
                    value = work(item)
                except Exception as e:
                    print('Hessen: übersprungen', item, e, flush=True)
                    continue
                with lock:
                    results.append((item, value))

        threads = [threading.Thread(target=run) for _ in range(6)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        return results

    def member(self, kind, e, n):
        def build():
            print('Hessen: lese einmalig die Verzeichnisse aller DGM1-Zips …', flush=True)
            found = {}
            for path, names in self.parallel(self.walk(self.roots['dgm1']), lambda p: remote_zip(self.resolve(p)).namelist()):
                for name in names:
                    m = re.search(self.terrain_pattern, name.rsplit('/', 1)[-1], re.I)
                    if m:
                        found.setdefault(f'{int(m.group(1))}_{int(m.group(2))}', [path, name])
            return found

        entry = cached_json('he-dgm1-zipindex.json', build).get(f'{e}_{n}')
        if not entry:
            return []
        return [lambda: remote_zip(self.resolve(entry[0])).read(entry[1])]

    def lod2_index(self):
        """{zip path: [south, west, north, east] in UTM meters} from the envelope at the start of each GML."""
        def envelope(path):
            z = remote_zip(self.resolve(path))
            name = next(m for m in z.namelist() if m.lower().endswith(('.gml', '.xml')))
            with z.open(name) as f:
                head = f.read(30000).decode('utf-8', 'replace')
            low = re.search(r'<gml:lowerCorner[^>]*>([^<]+)<', head).group(1).split()
            high = re.search(r'<gml:upperCorner[^>]*>([^<]+)<', head).group(1).split()
            return [float(low[1]), float(low[0]), float(high[1]), float(high[0])]

        def build():
            print('Hessen: lese einmalig die Ausdehnung aller LoD2-Zips …', flush=True)
            return {p: v for p, v in self.parallel(self.walk(self.roots['lod2']), envelope)}

        return cached_json('he-lod2-zipindex.json', build)

    def buildings(self, box):
        pts = [to_utm(box[a], box[b], self.zone) for a in ('south', 'north') for b in ('west', 'east')]
        xs, ys = [p[0] for p in pts], [p[1] for p in pts]
        found, available = {}, False
        for path, (s, w, nn, ee) in self.lod2_index().items():
            if s > max(ys) or nn < min(ys) or w > max(xs) or ee < min(xs):
                continue
            name = 'he-lod2-' + re.sub(r'[^A-Za-z0-9]+', '_', path)[-80:] + '.json.gz'

            def load(path=path):
                z = remote_zip(self.resolve(path))
                return b''.join(z.read(m) for m in z.namelist() if m.lower().endswith(('.gml', '.xml')))

            raw = cached_tile(name, [load], lambda data: citygml(data, self.zone))
            if raw is None:
                continue
            available = True
            for b in json.loads(gzip.decompress(raw)):
                lats, lngs = [v[0] for v in b['verts']], [v[1] for v in b['verts']]
                if max(lats) >= box['south'] and min(lats) <= box['north'] and max(lngs) >= box['west'] and min(lngs) <= box['east']:
                    found[b['id']] = b
        return list(found.values()) if available else None


PROVIDERS = [Bavaria(), BadenWuerttemberg(), NorthRhineWestphalia(), Hesse(), RhinelandPalatinate(), Saarland(),
             LowerSaxony(), Bremen(), Hamburg(), SchleswigHolstein(), MecklenburgVorpommern(), Brandenburg(),
             Berlin(), Saxony(), SaxonyAnhalt(), Thuringia()]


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
