"""Migrate the saved finite ray chain to current row IDs, through a given upper end.

Run with SageMath's Python. Only prefixes, bands and entrance menus are kept;
the verifier recomputes real intervals and noncentral bounds. Old geometry,
bin and type IDs are replaced using the selected table's exact metadata.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction
import json
from pathlib import Path
import sys

from sage.all import AA, QQ

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_intervals import (check_prefix_r, check_ratio_bin, derivative_ratio,
                              state_id, state_parameters)


def convert(source, meta, upper=QQ(6), *, covers=None, alive=None):
    """Return a V2 roots certificate for the saved chain up to upper.

    Example: '4322'/'32113' becomes pair 109 with 32 states, rather than
    the old pair 79 with 22 states. Its S bin is found in the new cuts.
    An entrance stores its child rows once; parent rows select it by ID
    and supply center=4 or 5 when the same entrance is reused.
    """
    if meta['language'] != '31313':
        raise ValueError('The saved ray chain uses the 31313 language')
    constant = (2221564096 + 283748 * AA(462).sqrt()) / 491993569
    if upper <= constant:
        raise ValueError('The ray target must end above c_F')
    cuts = (list(map(QQ, meta['ratio_cuts'])) if 'ratio_cuts' in meta else
            [QQ(meta['base'])**k for k in range(meta['low'], meta['high']+2)])
    bands = [tuple(map(QQ, band)) for band in meta['bands']]

    def concrete(a, b, band, kinds, selected=None):
        row = dict(a=a, b=b, band=band)
        left, right = selected if selected is not None else (state_id(word, meta) for word in (a, b))
        for word, index in zip((row['a'], row['b']), (left, right)):
            check_prefix_r(word, index, meta)
        anchors = [state_parameters(index, meta)[1] for index in (left, right)]
        scale = derivative_ratio(row['a'], row['b'], ('31313',),
                                 left_anchor=anchors[0], right_anchor=anchors[1])
        offset = next((i for i, (a, b) in enumerate(zip(cuts, cuts[1:])) if a <= scale <= b), None)
        if offset is None:
            raise ValueError('A saved root ratio lies outside the current grid')
        row.update(state_pair_id=left*len(meta['keys'])+right, bin=meta['low']+offset, types=kinds)
        check_ratio_bin(row, meta)
        return row

    def direct(old):
        if not old['proofs'] or any(proof['kernel'] != 'graph_wide' for proof in old['proofs']):
            raise ValueError('Expected direct proofs in the original table')
        kinds = sorted({bands.index(tuple(map(QQ, proof['band']))) for proof in old['proofs']})
        return concrete(old['a'], old['b'], old['band'], kinds)

    # Emit the endpoint as an ordinary concrete row, not a runtime special case.
    # '32113'/'4322' at center 4 gives pair 727, bin -8, type 32, band [0,1/8].
    endpoint = meta['additional_rows'][0]
    names = endpoint['states']
    words = [meta['additional_states'][name]['word'] for name in names]
    ids = [meta['named_state_ids'][name] for name in names]
    first_row = concrete(*words, endpoint['band'],
                         [bands.index(tuple(map(QQ, endpoint['band'])))], selected=ids)
    first_row['center'] = 4

    # Stored endpoints select candidates only. They are not verification inputs:
    # every selected interval is recomputed later, so a bad chain still fails.
    selected = []
    for old in source['finite_chain']:
        selected.append(old)
        a, b = map(QQ, old['covered_interval'][1])
        if a + b*AA(462).sqrt() >= upper:
            break
    else:
        raise ValueError('The saved finite chain does not reach the requested upper end')
    entrance_ids = sorted({row['entrance'] for row in selected if 'entrance' in row})
    new_ids = {old: new for new, old in enumerate(entrance_ids)}
    entrances = []
    for index in entrance_ids:
        old = source['initial_entrances'][index]
        entry = {key: old[key] for key in ('a', 'b', 'band')}
        entry['children'] = []
        if covers is None:
            for child in old['menu']:
                row = direct(child)
                row['append'] = [''.join(map(str, child[key])) for key in ('u', 'w')]
                entry['children'].append(row)
        else:
            # The revised entrances use the short ordinary table. In particular
            # the entries for 31/32 and 23/31 start at relative position 1/32.
            cover = covers[old['a'], old['b']]
            entry['band'] = cover['band']
            for u, v, lo, hi in cover['children']:
                row = concrete(old['a'] + u, old['b'] + v, [lo, hi], [])
                cell = row['state_pair_id'] * (len(cuts)-1) + row['bin'] - meta['low']
                row['types'] = [i for i, (a,b) in enumerate(bands)
                                if alive[cell*len(bands)+i] and QQ(lo) <= a and b <= QQ(hi)]
                if not row['types']:
                    raise ValueError(f'No adopted bands for {row}')
                row['append'] = [u, v]
                entry['children'].append(row)
        entrances.append(entry)
    rows = [first_row]
    for old in selected:
        if 'entrance' in old:
            row = {key: old[key] for key in ('a', 'b', 'band')}
            row['entrance'] = new_ids[old['entrance']]
            row['band'] = entrances[row['entrance']]['band']
        else:
            row = direct(old)
        row['center'] = old['center']
        rows.append(row)
    return {'schema': 'markov_interior_roots_v2', 'target': ['c_F', str(upper)],
            'endpoint': {'language': '31313', 'rows': rows, 'entrances': entrances}}


def fixed_family(meta, base_meta, base_alive):
    """Remap the saved ordinary family and add the named rows; require replay.

    A refined bin [s,t] copies its containing old bin's adoption byte.
    Example: splitting [1,3/2] at 5/4 copies the old byte to both new bins.
    Pair offsets must also change from left*22+right to left*32+right.
    This constructs proof input only; it does not assert the family is closed.
    """
    old_s = len(base_meta['keys'])
    old_b = base_meta['high']-base_meta['low']+1
    old_t = len(base_meta['bands'])
    if len(base_alive) != old_s**2*old_b*old_t or any(x not in (0,1) for x in base_alive):
        raise ValueError('Invalid base adoption array')
    cuts = list(map(Fraction,meta['ratio_cuts']))
    old_cuts = [Fraction(base_meta['base'])**k for k in range(base_meta['low'],base_meta['high']+2)]
    states = [meta['keys'].index(key) for key in base_meta['keys']]
    types = [meta['bands'].index(band) for band in base_meta['bands']]
    bins = [bisect_right(old_cuts,lower)-1 for lower in cuts[:-1]]
    for k, old in enumerate(bins):
        if not 0 <= old < old_b or not old_cuts[old] <= cuts[k] < cuts[k+1] <= old_cuts[old+1]:
            raise ValueError('New ratio bins do not refine the saved grid')
    s,b,t = len(meta['keys']),len(cuts)-1,len(meta['bands'])
    alive = bytearray(s*s*b*t)
    for left in range(old_s):
        for right in range(old_s):
            for k, old in enumerate(bins):
                source = ((left*old_s+right)*old_b+old)*old_t
                target = ((states[left]*s+states[right])*b+k)*t
                for kind, new_kind in enumerate(types):
                    alive[target+new_kind] = base_alive[source+kind]
    # Register only the specified named pairs/bins/bands, not their full product.
    for row in meta['additional_rows']:
        left,right = [meta['named_state_ids'][name] for name in row['states']]
        first,end = [cuts.index(Fraction(x)) for x in row['ratio']]
        kind = meta['bands'].index(row['band'])
        for k in range(first,end):
            alive[((left*s+right)*b+k)*t+kind] = 1
    return bytes(alive)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, help='Use a legacy chain with its own entrance menus')
    parser.add_argument('--metadata', type=Path, required=True)
    parser.add_argument('--upper', default='6')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--alive-output', type=Path,
                        help='Also migrate the saved original family and add the named rows')
    parser.add_argument('--base', type=Path, default=HERE.parent/'certificates/original',
                        help='Prefix for the base .meta.json and .alive.bin files')
    args = parser.parse_args()
    meta = json.loads(args.metadata.read_text())
    covers = alive = None
    if args.source is None or args.alive_output is not None:
        alive = fixed_family(meta, json.loads(args.base.with_suffix('.meta.json').read_text()),
                             args.base.with_suffix('.alive.bin').read_bytes())
    if args.source is None:
        args.source = HERE.parent/'old/Freiman/certificates/ray.json'
        entries = json.loads((HERE/'data/entrances.json').read_text())
        covers = {(e['a'], e['b']): e for e in entries}
    result = convert(json.loads(args.source.read_text()), meta, QQ(Fraction(args.upper)),
                     covers=covers, alive=alive)
    with args.output.open('x') as output:
        output.write(json.dumps(result, indent=2)+'\n')
    if args.alive_output is not None:
        with args.alive_output.open('xb') as output:
            output.write(alive)
