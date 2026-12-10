"""Replay the ray above the endpoint, optionally attaching a replayed endpoint."""

import argparse
import json
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[2]
FREIMAN = REPO / 'Freiman'
sys.path.insert(0, str(FREIMAN))
from proof import Kernel, bound_root, check_row, verify_entrances
from prepare import CF, K, Q, union


def main():
    if not __debug__:
        raise RuntimeError('Run verification without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path,
                        default=REPO / 'Markov_interior' / 'old' / 'certificates')
    parser.add_argument('--endpoint', action='store_true',
                        help='Read the exact center-interval report of search_endpoint.py from stdin')
    args = parser.parse_args()
    kernel = Kernel(FREIMAN / 'certificates')
    meta = json.loads((args.data / 'original.meta.json').read_text())
    assert 'periodic_anchor_digit' not in meta
    assert (args.data / 'original.alive.bin').read_bytes() == kernel.alive
    for key in ('bands', 'base', 'low', 'high', 'memory', 'prehistory_interval', 'prototypes'):
        assert meta[key] == kernel.meta[key], key
    assert meta['keys'] == kernel.meta['side_keys']
    assert meta['language'] == '31313'

    data = json.loads((FREIMAN / 'certificates' / 'ray.json').read_text())
    entrances, children = verify_entrances(data['initial_entrances'], kernel)

    def admit(row):
        if 'entrance' in row:
            slot = row['entrance']
            entry = data['initial_entrances'][slot]
            assert all(row[key] == entry[key] for key in ('a', 'b', 'band', 'interval'))
            return entrances[slot]
        return check_row(row, {'graph_wide': kernel})

    finite = []
    for row in data['finite_chain']:
        lower, upper = admit(row)
        center = row['center']
        a, b = (tuple(map(int, row[key])) for key in ('a', 'b'))
        theta = K(*bound_root(a, b, center)['theta_upper'])
        spectral = max(lower + center, theta), upper + center
        assert spectral[0] < spectral[1]
        assert [x.data() for x in spectral] == row['covered_interval']
        finite.append(spectral)
    upper_start = K(Q(13, 2))
    start, end = next((l, h) for l, h in union(finite) if l <= upper_start <= h)
    assert CF < start
    translated = union([admit(row) for row in data['translation_chain']])
    assert any(l <= K(Q(1, 2)) < K(Q(3, 2)) <= h for l, h in translated)
    report = {
        'scope': 'Requires exact regeneration and closure replay of the original table.',
        'markov_ray_start': start.data(),
        'markov_ray_start_decimal': float(start),
        'base_start_minus_cF_decimal': float(start - CF),
        'finite_chain_end_decimal': float(end),
        'finite_chain_rows': len(finite),
        'translation_rows': len(data['translation_chain']),
        'entrance_children': children,
    }
    if args.endpoint:
        endpoint = json.load(sys.stdin)
        low, high = (K(Q(x[0]), Q(x[2])) for x in endpoint['center_interval'])
        assert all(x[1] == x[3] == '0' for x in endpoint['center_interval'])
        a, b = (tuple(map(int, w)) for w in endpoint['root'])
        theta = K(*bound_root(a, b, endpoint['center'], threshold=low)['theta_upper'])
        assert theta <= low == CF < start <= high
        report.update({
            'scope': 'Requires replay of the original table and the additional rows.',
            'markov_ray_via_base_only_start': start.data(),
            'markov_ray_via_base_only_start_decimal': float(start),
            'markov_ray_start': low.data(),
            'markov_ray_start_decimal': float(low),
            'endpoint_noncentral_upper_decimal': float(theta),
            'endpoint_overlap_decimal': float(high - start),
        })
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
