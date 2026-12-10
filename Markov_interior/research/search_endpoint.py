"""Discover or replay a finite refinement of a Markov interior successor table."""

import argparse
from dataclasses import replace
import json
from math import lcm
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory

from sage.all import AA, QQ, PolynomialRing

from refined_table import (Atlas, DIGITS, Edge, Geometry, OLD, collect, cycle_row,
                           contains, phase, point_row, Row, suggested_cycles)
from prepare import (continuant_parameters, cylinder_hull, extremal_tail_cycle,
                     serialize_quadratic, suffix_state)
from verify import verify_table

POLYNOMIALS = PolynomialRing(QQ, 't')


def word_pair(raw, alphabet, *, allow_empty=False):
    words = tuple(tuple(map(int, word)) for word in raw)
    assert len(words) == 2
    assert all((word or allow_empty) and all(d in alphabet for d in word) for word in words)
    return words


def spell(words):
    return [''.join(map(str, word)) for word in words]


def read_band(raw):
    lo, hi = map(QQ, raw)
    assert 0 <= lo < hi <= 1
    return lo, hi


def real_record(value):
    real = AA(value)
    poly = real.minpoly()
    if poly.degree() == 1:
        return str(-poly[0] / poly[1])
    roots = sorted(poly.roots(AA, multiplicities=False))
    return {'polynomial': list(map(str, poly.list())), 'root': roots.index(real)}


def read_real(record):
    if isinstance(record, str):
        return QQ(record)
    poly = POLYNOMIALS(list(map(QQ, record['polynomial'])))
    assert poly.degree() >= 1
    roots = sorted(poly.roots(AA, multiplicities=False))
    index = record['root']
    assert type(index) is int and 0 <= index < len(roots)
    return roots[index]


def row_record(row, menu):
    return {
        'words': spell(row.words),
        'shapes': [list(map(str, shape)) for shape in row.shapes],
        'references': list(map(real_record, row.refs)),
        'ratio': list(map(real_record, row.ratio)),
        'band': list(map(str, row.band)),
        'menu': [[*spell(edge.extensions), *map(str, edge.band), edge.destination] for edge in menu],
    }


def extremal_return(words):
    tails = [extremal_tail_cycle(suffix_state(word), len(word) % 2 == 0) for word in words]
    if any(pre for pre, _ in tails):
        raise ValueError('The bounded search requires purely periodic lower extremal tails')
    size = lcm(*(len(period) for _, period in tails))
    return tuple(period * (size // len(period)) for _, period in tails)


def proposed_bands(row):
    grid = 128
    k = round(float(phase(row, Geometry(row)).center()) * grid)
    for radius in range(1, 4):
        if 0 <= k - radius and k + radius <= grid:
            yield QQ((k - radius, grid)), QQ((k + radius, grid))


def close_row(atlas, rows, i, seed, depth, nodes):
    row = rows[i]
    geom = Geometry(row)
    representative = point_row(row.words, row.band)
    point = Geometry(representative)
    candidates, _, fringe, _, _ = collect(
        atlas, row, geom, [seed], max_depth=depth, max_nodes=nodes, projection=point)
    direct = geom.select(candidates, row.band)
    if direct:
        return direct, None, None, None
    # On a box, projected membership can miss candidate pairs. Use a second
    # exploration at the representative to propose periods for the full box.
    _, _, fringe_at_point, _, _ = collect(
        atlas, representative, point, [seed], max_depth=depth, max_nodes=nodes)
    choices = suggested_cycles([*fringe_at_point, *fringe])[:4]
    for stem, periods in choices:
        for n in range(2, 7):
            entrance = tuple(s + p * n for s, p in zip(stem, periods))
            extra = cycle_row(row, entrance, periods, row.band)
            if extra is None:
                continue
            for band in proposed_bands(extra):
                trial = replace(extra, band=band)
                extended = [*rows, trial]
                slot = len(rows)
                loop = Edge(periods, band, slot)
                entry = Edge(entrance, band, slot)
                if not atlas.check(trial, loop, extended) or not atlas.check(row, entry, extended):
                    continue
                trial_geom = Geometry(trial)
                trial_point = Geometry(point_row(trial.words, band))
                candidates, _, _, _, _ = collect(
                    atlas, trial, trial_geom, [loop], max_depth=min(30, depth),
                    max_nodes=nodes, projection=trial_point)
                loop_menu = trial_geom.select(candidates, band)
                if not loop_menu:
                    continue
                candidates, _, _, _, _ = collect(
                    atlas, row, geom, [seed, entry], max_depth=min(42, depth),
                    max_nodes=nodes, projection=point)
                menu = geom.select(candidates, row.band)
                if menu:
                    return menu, trial, (entrance, periods), loop_menu
    return None, None, None, None


def discover(atlas, words, band, center, warmup, depth, nodes):
    periods = extremal_return(words)
    initial = [point_row(tuple(w + p * i for w, p in zip(words, periods)), band)
               for i in range(warmup)]
    repeat = cycle_row(initial[-1], periods, periods, band)
    if repeat is None:
        raise ValueError('The two extremal periods have different derivative multipliers')
    rows = [*initial, repeat]
    menus = [None] * len(rows)
    for i in range(warmup + 1):
        row = rows[i]
        seed = Edge(periods, band, min(i + 1, warmup))
        if not atlas.check(row, seed, rows):
            raise ValueError(f'Extremal return fails the box test at row {i}')
        menu, extra, discovery, loop = close_row(atlas, rows, i, seed, depth, nodes)
        if menu is None:
            raise ValueError(f'Bounded search left row {i} unresolved')
        menus[i] = menu
        if extra is not None:
            entrance, periods_found = discovery
            rows.append(extra)
            menus.append(loop)
            print(f'Row {i}: discovered entrance {spell(entrance)} '
                  f'and return {spell(periods_found)}', file=sys.stderr, flush=True)
    return {'version': 1, 'table': atlas.table.name, 'center': center,
            'rows': [row_record(row, menu) for row, menu in zip(rows, menus)]}


def replay(atlas, data):
    assert data['version'] == 1 and data['table'] == atlas.table.name
    assert type(data['center']) is int and data['center'] > 0
    assert data['rows']
    rows = []
    for spec in data['rows']:
        words = word_pair(spec['words'], (1, 2, 3, 4))
        assert all(len(w) >= atlas.table.meta['memory'] and suffix_state(w) is not None
                   for w in words)
        shapes = tuple(tuple(map(QQ, pair)) for pair in spec['shapes'])
        refs = tuple(map(read_real, spec['references']))
        ratio = tuple(map(read_real, spec['ratio']))
        band = read_band(spec['band'])
        assert len(shapes) == len(refs) == 2 and all(0 < x < 1 for x in refs)
        assert len(ratio) == 2 and 0 < ratio[0] <= ratio[1]
        assert all(0 <= low <= high <= 1 for low, high in shapes)
        rows.append(Row(words, shapes, refs, ratio, band))
    root = rows[0]
    r, s, rho = continuant_parameters(*root.words)
    root_ratio = rho * ((1 + r * root.refs[0]) / (1 + s * root.refs[1])) ** 2
    assert contains(root.shapes[0], (r, r)) and contains(root.shapes[1], (s, s))
    assert contains(root.ratio, (root_ratio, root_ratio))
    edges = 0
    for i, (row, spec) in enumerate(zip(rows, data['rows'])):
        menu = []
        for a, b, lo, hi, destination in spec['menu']:
            assert destination is None or type(destination) is int
            edge = Edge(word_pair((a, b), DIGITS, allow_empty=True),
                        read_band((lo, hi)), destination)
            assert atlas.check(row, edge, rows), ('unadopted destination', i, edge)
            menu.append(edge)
        assert Geometry(row).check_chain(row.band, menu), ('uncovered band', i)
        edges += len(menu)
    a, b = map(cylinder_hull, root.words)
    low, high = a[0] + b[0] + data['center'], a[1] + b[1] + data['center']
    endpoints = [low + p * (high - low) for p in root.band]
    return {'additional_rows': len(rows), 'successor_edges': edges,
            'root': spell(root.words), 'center': data['center'],
            'center_interval': [serialize_quadratic(v) for v in endpoints],
            'center_interval_decimal': list(map(float, endpoints))}


def replay_base(data, table):
    data_format = table.meta.get('format')
    if data_format not in (None, 'FREIMAN_DYADIC_GRAPH_V2'):
        raise ValueError(f'Unknown base table format: {data_format}')
    version = 'V1' if data_format is None else 'V2'
    directory = OLD if version == 'V1' else OLD.parent
    with TemporaryDirectory(prefix='refined-table-') as temporary:
        work = Path(temporary)
        binary = work / 'kernel'
        subprocess.run(['c++', '-O3', '-std=c++17', '-pthread',
                        directory / 'kernel.cpp', '-o', binary], check=True)
        if version == 'V2':
            # Load by path since discovery imports V1 modules.
            verify_v2 = run_path(str(directory / 'verify.py'))['verify_table']
            report = verify_v2(data, table.name, binary, work)
        else:
            report = verify_table(data, table.name, binary, None, work)
    return {'format': version, **report}


def main():
    if not __debug__:
        raise RuntimeError('Run verification without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=OLD / 'certificates')
    sub = parser.add_subparsers(dest='command', required=True)
    search = sub.add_parser('discover')
    search.add_argument('certificate', type=Path)
    search.add_argument('--root', required=True, help='Two outward words separated by a comma')
    search.add_argument('--band', required=True, help='Two relative endpoints separated by a comma')
    search.add_argument('--center', type=int, required=True)
    search.add_argument('--table', default='original', choices=('original', 'table'))
    search.add_argument('--warmup', type=int, default=2)
    search.add_argument('--depth', type=int, default=46)
    search.add_argument('--nodes', type=int, default=10_000)
    saved = sub.add_parser('replay')
    saved.add_argument('certificate', type=Path)
    saved.add_argument('--verify-base', action='store_true')
    saved.add_argument('--markov-ray', action='store_true')
    args = parser.parse_args()
    if args.command == 'discover':
        if min(args.warmup, args.depth, args.nodes, args.center) < 1:
            parser.error('Warmup, depth, nodes and center must be positive')
        atlas = Atlas(args.data, args.table)
        words = word_pair(args.root.split(','), (1, 2, 3, 4))
        band = read_band(args.band.split(','))
        try:
            data = discover(atlas, words, band, args.center, args.warmup, args.depth, args.nodes)
        except ValueError as error:
            sys.exit(f'UNKNOWN: {error}')
        report = replay(atlas, data)
        args.certificate.write_text(json.dumps(data, indent=2) + '\n')
    else:
        data = json.loads(args.certificate.read_text())
        atlas = Atlas(args.data, data['table'])
        report = replay(atlas, data)
        if args.verify_base or args.markov_ray:
            report['base_table'] = replay_base(args.data, atlas.table)
        if args.markov_ray:
            assert atlas.table.name == 'original'
            completed = subprocess.run(
                [sys.executable, '-B', '-S', Path(__file__).with_name('ray_tail.py'),
                 '--data', args.data, '--endpoint'],
                input=json.dumps(report), text=True, check=True, stdout=subprocess.PIPE)
            report['markov_ray'] = json.loads(completed.stdout)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
