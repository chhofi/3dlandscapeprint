#!/usr/bin/env python3
"""Loads a small area in every state through server.py's providers and reports what came back.

    python3 check_sources.py [state ...]     e.g. python3 check_sources.py NW HE

The first run downloads tiles (and for Hessen the zip directories, a few minutes); later runs use .geocache/.
"""
import sys
import time

import server

# A spot in a city of each state: (lat, lng)
PLACES = {
    'BY': ('München', 48.1374, 11.5755), 'BW': ('Stuttgart', 48.7784, 9.1800),
    'NW': ('Köln', 50.9413, 6.9583), 'HE': ('Frankfurt', 50.1109, 8.6821),
    'RP': ('Mainz', 49.9990, 8.2730), 'SL': ('Saarbrücken', 49.2333, 6.9950),
    'NI': ('Hannover', 52.3745, 9.7386), 'HB': ('Bremen', 53.0758, 8.8072),
    'HH': ('Hamburg', 53.5503, 9.9930), 'SH': ('Kiel', 54.3233, 10.1228),
    'MV': ('Schwerin', 53.6288, 11.4148), 'BB': ('Potsdam', 52.3989, 13.0657),
    'BE': ('Berlin', 52.5163, 13.3777), 'SN': ('Dresden', 51.0504, 13.7373),
    'ST': ('Halle', 51.4825, 11.9697), 'TH': ('Erfurt', 50.9787, 11.0328),
}
PROVIDER = {'BY': 'Bavaria', 'BW': 'BadenWuerttemberg', 'NW': 'NorthRhineWestphalia', 'HE': 'Hesse',
            'RP': 'RhinelandPalatinate', 'SL': 'Saarland', 'NI': 'LowerSaxony', 'HB': 'Bremen', 'HH': 'Hamburg',
            'SH': 'SchleswigHolstein', 'MV': 'MecklenburgVorpommern', 'BB': 'Brandenburg', 'BE': 'Berlin',
            'SN': 'Saxony', 'ST': 'SaxonyAnhalt', 'TH': 'Thuringia'}


def main():
    states = [s.upper() for s in sys.argv[1:]] or list(PLACES)
    failed = 0
    for state in states:
        name, lat, lng = PLACES[state]
        provider = next(p for p in server.PROVIDERS if type(p).__name__ == PROVIDER[state])
        box = {'south': lat - 0.003, 'north': lat + 0.003, 'west': lng - 0.004, 'east': lng + 0.004}
        start = time.time()
        try:
            terrain = provider.terrain(box, 16)
            cells = [v for row in terrain or [] for v in row if v is not None]
            buildings = provider.buildings(box)
            ok = len(cells) == 17 * 17 and bool(buildings)
            heights = f'{min(cells):.1f}–{max(cells):.1f} m' if cells else '–'
            print(f'{"OK " if ok else "FEHLT"} {state} {name:12} Gelände {len(cells):3}/289 ({heights}), '
                  f'Gebäude {len(buildings or [])}, {time.time() - start:.0f} s', flush=True)
        except Exception as e:
            ok = False
            print(f'FEHLER {state} {name:12} {type(e).__name__}: {e}', flush=True)
        failed += not ok
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
