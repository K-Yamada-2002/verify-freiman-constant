"""Encode the endpoint certificate and the original table for the V2 C++ verifier.

The D56 input uses the ordinary V2 state, transition and adoption records.
This program builds their numerical geometry. The C++ verifier checks the
successor covers of the whole combined table.
"""

import argparse
from bisect import bisect_right
from contextlib import ExitStack
from dataclasses import replace
from itertools import product
import json
from pathlib import Path

from sage.all import AA, QQ

from refined_table import Atlas, Edge, Row, contains, endpoints, range_of, ref_scale
from prepare import continuant_parameters, cylinder_hull, serialize_quadratic
from search_endpoint import read_real

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'certificates'
BITS = 56
D = 1 << BITS
BASE_D = 1 << 48


def numerators(lo, hi):
    return AA(lo * D).floor(), AA(hi * D).ceil()


def interval_record(lo, hi):
    return ' '.join(map(str, numerators(lo, hi)))


def scale_record(record, positions):
    fields = record.split()
    for i in positions:
        fields[i] = str(int(fields[i]) * (D // BASE_D))
    return ' '.join(fields)


def base_blocks(atlas):
    lines = (BASE / 'original.dat').read_text().splitlines()
    magic, *counts = lines[0].split()
    assert magic == 'FREIMAN_DYADIC_GRAPH_V2'
    states, extensions, low, high, types, pairs = map(int, counts)
    assert states == len(atlas.table.ids) and types == atlas.table.T
    assert (low, high) == (atlas.table.meta['low'], atlas.table.meta['high'])
    first_pair = 1 + types
    pair_records = lines[first_pair:first_pair + pairs]
    cursor = first_pair + pairs + high - low + 2
    blocks = []
    last_tag = 0
    for _ in range(states):
        endpoint_count = int(lines[cursor + 1].split()[-1])
        first_extension = cursor + 2 + endpoint_count
        block = [scale_record(lines[cursor], (0, 1)),
                 scale_record(lines[cursor + 1], (1, 2))]
        block += [scale_record(line, (0, 1)) for line in lines[cursor + 2:first_extension]]
        for line in lines[first_extension:first_extension + extensions]:
            if line == '-1':
                block.append(line)
            else:
                last_tag = max(last_tag, int(line.split()[2]))
                block.append(scale_record(line, (3, 4)))
        cursor = first_extension + extensions
        blocks.append(block)
    assert cursor == len(lines)
    return extensions, blocks, pair_records, last_tag


def read_rows(certificate):
    rows, moves = [], []
    for spec in certificate['rows']:
        ratios = tuple(map(read_real, spec['ratio']))
        low, high = numerators(*ratios)
        # Leave room for a closed bin even when the certified ratio is a point.
        box = QQ((low - 16, D)), QQ((high + 16, D))
        rows.append(Row(tuple(tuple(map(int, w)) for w in spec['words']),
                        tuple(tuple(map(QQ, s)) for s in spec['shapes']),
                        tuple(map(read_real, spec['references'])), box,
                        tuple(map(QQ, spec['band']))))
        moves.append([Edge((tuple(map(int, a)), tuple(map(int, b))),
                           (QQ(lo), QQ(hi)), dest)
                      for a, b, lo, hi, dest in spec['menu']])
    return rows, moves


def enclose_transfers(rows, moves):
    """Keep the images inside the new boxes after dyadic scale rounding."""
    for _ in range(len(rows) + 1):
        changed = False
        for i, edges in enumerate(moves):
            for edge in edges:
                j = edge.destination
                if j is None:
                    continue
                source, target = rows[i], rows[j]
                left, right = [ref_scale(u, ref, dest, shape) for u, ref, dest, shape in
                               zip(edge.extensions, source.refs, target.refs, source.shapes)]
                if left[0] == left[1] == right[0] == right[1]:
                    image = source.ratio
                else:
                    a, b = numerators(*left)
                    c, d = numerators(*right)
                    assert a > 0 and c > 0
                    lo, hi = numerators(source.ratio[0] * QQ((c, b)),
                                        source.ratio[1] * QQ((d, a)))
                    image = QQ((lo, D)), QQ((hi, D))
                if not contains(target.ratio, image):
                    rows[j] = replace(target, ratio=(min(target.ratio[0], image[0]),
                                                    max(target.ratio[1], image[1])))
                    changed = True
        if not changed:
            return
    raise ValueError('The supplemental ratio boxes did not stabilize')


def extra_blocks(atlas, rows, moves, extensions, last_tag):
    base_count = len(atlas.table.ids)
    records = [[{} for _ in range(2)] for _ in rows]
    tails = [[{} for _ in range(2)] for _ in rows]
    tags = {}
    pairs = []

    def transition(i, side, extension_id, word, destination):
        row = rows[i]
        if destination is None:
            child, scale = atlas.old_side(row.words[side], word, row.shapes[side], row.refs[side])
        else:
            child = base_count + 2 * destination + side
            scale = ref_scale(word, row.refs[side], rows[destination].refs[side], row.shapes[side])
        tag = 0
        if scale[0] == scale[1]:
            tag = tags.setdefault(scale[0], last_tag + len(tags) + 1)
        ids = tails[i][side]
        left, right = (ids.setdefault(value, len(ids)) for value in endpoints(row.words[side], word))
        records[i][side][extension_id] = f'{child} 0 {tag} {interval_record(*scale)} {left} {right}'

    for i, edges in enumerate(moves):
        for side in range(2):
            transition(i, side, 0, (), i)
        for edge in edges:
            assert atlas.check(rows[i], edge, rows), (i, edge)
            for side, word in enumerate(edge.extensions):
                transition(i, side, extensions + side, word, edge.destination)
            pairs.append(f'{extensions} {extensions + 1} 0')
            extensions += 2

    blocks = []
    for i, row in enumerate(rows):
        for side, (word, shape, ref) in enumerate(zip(row.words, row.shapes, row.refs)):
            a, b = endpoints(word)
            (al, ah), (bl, bh) = [
                range_of((1 + r * ref) / (1 + r * t) for r in shape) for t in (a, b)
            ]
            width = (-1)**len(word) * (b - a)
            ids = tails[i][side]
            anchor = ids.setdefault(ref, len(ids))
            blocks.append([
                interval_record(width * al * bl, width * ah * bh),
                f'{len(word) % 2} {interval_record(*shape)} {anchor} {len(ids)}',
                *(interval_record(x, x) for x in ids),
                *(records[i][side].get(j, '-1') for j in range(extensions)),
            ])
    return extensions, blocks, pairs


def write_table(output, atlas, rows, moves):
    base_extensions, normal, pairs, last_tag = base_blocks(atlas)
    extensions, extra, extra_pairs = extra_blocks(atlas, rows, moves, base_extensions, last_tag)
    bands = list(dict.fromkeys([*atlas.bands, *(row.band for row in rows)]))
    cuts = sorted(set([*atlas.cuts, *(v for row in rows for v in row.ratio)]))
    state_count = len(normal) + len(extra)
    bin_count = len(cuts) - 1
    low = atlas.table.meta['low']
    types = len(bands)
    def offset(a, b, k):
        return ((a * state_count + b) * bin_count + k) * types

    old_bins = [bisect_right(atlas.cuts, lo) - 1 for lo in cuts[:-1]]
    assert all(atlas.cuts[k] <= lo < hi <= atlas.cuts[k + 1]
               for lo, hi, k in zip(cuts, cuts[1:], old_bins))
    alive = bytearray(state_count * state_count * bin_count * types)
    for a, b in product(range(len(normal)), repeat=2):
        for k, old_bin in enumerate(old_bins):
            first = ((a * len(normal) + b) * atlas.table.B + old_bin) * atlas.table.T
            target = offset(a, b, k)
            alive[target:target + atlas.table.T] = atlas.table.bits[first:first + atlas.table.T]
    for i, row in enumerate(rows):
        kind = bands.index(row.band)
        for k, (lo, hi) in enumerate(zip(cuts, cuts[1:])):
            if contains(row.ratio, (lo, hi)):
                alive[offset(len(normal) + 2 * i, len(normal) + 2 * i + 1, k) + kind] = 1
    numeric_path = output.with_suffix('.dat')
    alive_path = output.with_suffix('.alive.bin')
    with ExitStack() as rollback:
        with numeric_path.open('x') as stream:
            rollback.callback(numeric_path.unlink)
            stream.write(f'FREIMAN_DYADIC_GRAPH_V2_D56 {state_count} {extensions} '
                         f'{low} {low + bin_count - 1} {types} {len(pairs) + len(extra_pairs)}\n')
            for lo, hi in bands:
                stream.write(interval_record(lo, hi) + '\n')
            stream.write('\n'.join(pairs + extra_pairs) + '\n')
            for cut in cuts:
                stream.write(interval_record(cut, cut) + '\n')
            for block in normal:
                stream.write('\n'.join(block) + '\n' + '-1\n' * (extensions - base_extensions))
            for block in extra:
                stream.write('\n'.join(block) + '\n')
        with alive_path.open('xb') as stream:
            rollback.callback(alive_path.unlink)
            stream.write(alive)
        rollback.pop_all()


def main():
    if not __debug__:
        raise RuntimeError('Run the exact generator without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='Output prefix for the V2 D56 data and adoption array')
    args = parser.parse_args()
    certificate = json.loads((HERE / 'endpoint.json').read_text())
    atlas = Atlas(BASE, 'original')
    assert certificate['version'] == 1 and certificate['table'] == atlas.table.name
    rows, moves = read_rows(certificate)
    enclose_transfers(rows, moves)
    a, b = rows[0].words
    r, s, rho = continuant_parameters(a, b)
    ref_a, ref_b = rows[0].refs
    actual_ratio = rho * ((1 + r * ref_a) / (1 + s * ref_b)) ** 2
    assert contains(rows[0].ratio, (actual_ratio, actual_ratio))
    assert all(contains(sh, (v, v)) for sh, v in zip(rows[0].shapes, (r, s)))
    center = certificate['center']
    l, h = [center + sum(cylinder_hull(word)[k] for word in (a, b)) for k in range(2)]
    bounds = [l + p * (h - l) for p in rows[0].band]
    write_table(args.output, atlas, rows, moves)
    print(json.dumps({'root': [''.join(map(str, w)) for w in (a, b)],
                      'center': center, 'center_interval': [serialize_quadratic(v) for v in bounds]},
                     indent=2))


if __name__ == '__main__':
    main()
