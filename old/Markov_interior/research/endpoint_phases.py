"""Inspect all extremal extensions of an entry with purely periodic lower tails.

This reads adoption bytes and never treats their survival as evidence of closure.
Each pair of prefixes considered here has the same lower endpoint as the entry.
"""

import argparse
from bisect import bisect_left, bisect_right
from itertools import product
from pathlib import Path

from sage.all import QQ

from refined_table import Atlas, ref_scale
from prepare import (continuant_bounds, continuant_parameters, cylinder_hull,
                     extremal_tail_cycle, oriented_tail_endpoints, prefix_state_key,
                     root_derivative_ratio, suffix_state)
from proof import union


def lower_phases(word, period, memory):
    # Once the whole suffix used by the abstract state is supplied by the
    # appended period, adding more full periods keeps the same state key.
    for length in range(memory + len(period)):
        tail = (period * (length // len(period) + 1))[:length]
        phase = period[length % len(period):] + period[:length % len(period)]
        yield word + tail, phase, length >= memory


def scales_in_grid(ratio, multiplier, cuts, repeat_left, repeat_right):
    if cuts[0] <= ratio <= cuts[-1]:
        yield 0, ratio
    if repeat_right:
        value = ratio * multiplier
        exponent = 1
        while value >= cuts[0]:
            if value <= cuts[-1]:
                yield exponent, value
            value *= multiplier
            exponent += 1
    if repeat_left:
        value = ratio / multiplier
        exponent = -1
        while value <= cuts[-1]:
            if value >= cuts[0]:
                yield exponent, value
            value /= multiplier
            exponent -= 1


def inspect(atlas, words):
    table = atlas.table
    depth = max(table.meta['memory'], max(map(len, table.meta['forbidden'])) - 1)
    preperiods, periods = zip(*(extremal_tail_cycle(suffix_state(w), len(w) % 2 == 0)
                                for w in words))
    if any(preperiods):
        raise ValueError('Entry does not have purely periodic lower tails')
    assert all(len(period) % 2 == 0 for period in periods)
    initial = continuant_parameters(*words)
    assert all(QQ(1) / 4 <= r <= QQ(4) / 5 for r in initial[:2])
    cells = set()
    covered = set()
    best = None
    for (a, u, more_left), (b, v, more_right) in product(
            lower_phases(words[0], periods[0], depth),
            lower_phases(words[1], periods[1], depth)):
        ids = [table.ids.get(prefix_state_key(w, table.meta['memory'])) for w in (a, b)]
        if None in ids:
            continue
        r, s, _ = continuant_parameters(a, b)
        r_boxes = [continuant_bounds(word, table.meta['memory']) for word in (a, b)]
        if not all(low <= shape <= high for (low, high), shape in zip(r_boxes, (r, s))):
            continue
        growth = [ref_scale(ext, oriented_tail_endpoints(word)[0],
                            oriented_tail_endpoints(word + ext)[0], (shape, shape))
                  for word, ext, shape in zip((a, b), (u, v), (r, s))]
        (left, left_upper), (right, right_upper) = growth
        if not 0 < left == left_upper == right == right_upper < 1:
            raise ValueError('The paired periods do not have a common multiplier')
        start = root_derivative_ratio(a, b)
        for delta, ratio in scales_in_grid(start, left, atlas.cuts, more_left, more_right):
            first = max(0, bisect_left(atlas.cuts, ratio) - 1)
            last = min(table.B - 1, bisect_right(atlas.cuts, ratio) - 1)
            for k in range(first, last + 1):
                cell = (ids[0] * len(table.ids) + ids[1]) * table.B + k
                cells.add(cell)
                offset = cell * table.T
                if not any(table.bits[offset:offset + 2]):
                    continue
                covered.add(cell)
                merged = union([band for i, band in enumerate(atlas.bands)
                                if table.bits[offset + i]])
                x, y = a + u * max(-delta, 0), b + v * max(delta, 0)
                ax, bx = map(cylinder_hull, (x, y))
                width = merged[0][1] * (ax[1] - ax[0] + bx[1] - bx[0])
                if best is None or width > best[0]:
                    best = width, x, y, k + table.meta['low']
    return cells, covered, best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('--name', default='original')
    parser.add_argument('--root', required=True, help='Two outward words separated by a comma')
    parser.add_argument('--bits', type=Path, help='Inspect candidate bytes instead of the saved table')
    args = parser.parse_args()
    words = tuple(tuple(map(int, word)) for word in args.root.split(','))
    atlas = Atlas(args.data, args.name)
    if args.bits:
        bits = args.bits.read_bytes()
        assert len(bits) == len(atlas.table.bits) and all(b in (0, 1) for b in bits)
        atlas.table.bits = bits
    cells, covered, best = inspect(atlas, words)
    print(f'{len(cells)} reached cells, {len(covered)} with a band starting at zero')
    if best:
        width, a, b, exponent = best
        print('Widest candidate:', ''.join(map(str, a)), ''.join(map(str, b)),
              f'bin {exponent}, width {float(width):.16g}')


if __name__ == '__main__':
    main()
