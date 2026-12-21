"""Convert the five research endpoint rows to prepare.py's states/rows JSON.

Run with SageMath's Python. The thesis intervals are exact rationals.
Check their named ratio transfers at 56 bits before writing definitions.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from sage.all import AA, QQ, PolynomialRing

HERE = Path(__file__).resolve().parent
# Import the current generator when running this script from tools/.
sys.path.insert(0, str(HERE.parent))
from prepare import derivative_scale_bounds, periodic_tail_value, tail_endpoints

DENOMINATOR = 1 << 56
FORBIDDEN = ('31313',)
POLYNOMIALS = PolynomialRing(QQ, 't')


def rational_interval(bounds):
    """Read the decimal strings of Section 6.2 without binary floating point."""
    lower, upper = (QQ(Fraction(value)) for value in bounds)
    if lower > upper:
        raise ValueError(f'Reversed interval: {bounds}')
    return lower, upper


def read_real(record):
    """Read a rational or the indexed real root of an exact polynomial.

    Coefficients start with the constant term. For example,
    {'polynomial': ['-1','3','1'], 'root': 1} is [0; overline(3)].
    """
    if isinstance(record, str):
        return QQ(record)
    polynomial = POLYNOMIALS(list(map(QQ, record['polynomial'])))
    return sorted(polynomial.roots(AA, multiplicities=False))[record['root']]


def outward(bounds):
    """Enclose bounds by multiples of 2^-56; [1/3,1/3] becomes two neighbors."""
    lower, upper = bounds
    return (QQ(AA(lower * DENOMINATOR).floor()) / DENOMINATOR,
            QQ(AA(upper * DENOMINATOR).ceil()) / DENOMINATOR)


def successor_ratio(source, target, appends, ratio):
    """Return the ratio image using the same rounded scales as the kernel.

    Each side is (word, r bounds, reference). If left scale is [a,b] and
    right scale is [c,d], S in [s,t] maps into [s*c/b,t*d/a]. Equal exact
    constant scales cancel, e.g. periodic '33'/'33' keeps S unchanged.
    """
    scales = [derivative_scale_bounds(word, extension, r_bounds, FORBIDDEN,
                                     parent_anchor=anchor, child_anchor=child_anchor)
              for (word, r_bounds, anchor), (_, _, child_anchor), extension
              in zip(source, target, appends, strict=True)]
    left, right = scales
    if left[0] == left[1] == right[0] == right[1]:
        return ratio
    # The kernel uses outward-rounded parent cuts for nonconstant transfers.
    ratio = outward(ratio)
    a, b = outward(left)
    c, d = outward(right)
    if a <= 0 or c <= 0:
        raise ValueError('56-bit scale rounding reached zero')
    return outward((ratio[0] * c / b, ratio[1] * d / a))


def convert(certificate):
    """Return {'states': ..., 'rows': ...} for the five endpoint rows.

    Row 0 becomes states endpoint_0_left/right with words '32113'/'4322'.
    Its r boxes are [17/61,17/61] and [30/73,30/73]; both anchors are null
    (lower-tail references). Rows 3 and 4 use the periodic '3' reference.
    Named successors select both target states; ordinary successors keep
    their words but discard the old menu's band witness. The kernel selects
    available child bands and checks coverage itself.
    """
    if certificate['version'] not in (1, 2) or (certificate['table'], certificate['center']) != ('original', 4):
        raise ValueError('Expected the original-language endpoint certificate')
    fixed = certificate['version'] == 2
    old_rows = certificate['rows']
    if not old_rows:
        raise ValueError('Expected endpoint rows')
    names = [[f'endpoint_{i}_{side}' for side in ('left', 'right')] for i in range(len(old_rows))]
    states, rows, parameters = {}, [], []
    periodic = periodic_tail_value('', '3')
    for i, old in enumerate(old_rows):
        sides = []
        for name, word, bounds, reference in zip(names[i], old['words'], old['shapes'],
                                                old['references'], strict=True):
            anchor = read_real(reference)
            if anchor == tail_endpoints(word, '', FORBIDDEN)[0]:
                anchor_record = None
            elif anchor == periodic:
                anchor_record = {'preperiod': '', 'period': '3'}
            else:
                raise ValueError(f'Unrecognized reference for {name}')
            bounds = rational_interval(bounds)
            states[name] = {'word': word, 'r': list(map(str, bounds)), 'anchor': anchor_record}
            sides.append((word, bounds, anchor))
        parameters.append(sides)
        if fixed:
            ratio = rational_interval(old['ratio'])
        else:
            # Legacy discovery files can supply a single algebraic point.
            lower, upper = outward(tuple(map(read_real, old['ratio'])))
            padding = QQ(16) / DENOMINATOR
            ratio = lower - padding, upper + padding
        rows.append({'states': names[i], 'ratio': ratio,
                     'band': old['band'], 'successors': []})
        for left, right, _, _, destination in old['menu']:
            if destination is None:
                # '1'/'' enters two ordinary states. Null on the empty side
                # would instead stay in endpoint_0_right, changing the reference.
                targets = [None if word else {'ordinary': True} for word in (left, right)]
            else:
                targets = names[destination]
            rows[-1]['successors'].append({'append': [left, right], 'states': targets})

    # Check each named transfer. Only the legacy format can enlarge the bins.
    for _ in range(len(rows) + 1):
        changed = False
        for i, old in enumerate(old_rows):
            for left, right, _, _, j in old['menu']:
                if j is None:
                    continue
                image = successor_ratio(parameters[i], parameters[j], (left, right), rows[i]['ratio'])
                lower, upper = rows[j]['ratio']
                enlarged = min(lower, image[0]), max(upper, image[1])
                if enlarged != rows[j]['ratio']:
                    if fixed:
                        raise ValueError(f'Ratio image from g{i} does not fit g{j}: {image}')
                    rows[j]['ratio'] = enlarged
                    changed = True
        if not changed:
            for row in rows:
                row['ratio'] = list(map(str, row['ratio']))
            return {'states': states, 'rows': rows}
    raise ValueError('Endpoint ratio enclosures did not stabilize')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path,
                        default=HERE / 'data/endpoint.json')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = convert(json.loads(args.source.read_text()))
    with args.output.open('x') as output:
        output.write(json.dumps(result, indent=2) + '\n')
