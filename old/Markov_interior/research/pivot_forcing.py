"""Exact finite checks for the forced pair of periodic tails in the V2 obstruction."""

from collections import Counter
from functools import cache
from itertools import product
import json

from sage.all import AA, QQ

from refined_table import DIGITS, map_ratio, range_of, ref_scale
from prepare import (continuant_parameters, evaluate_cf, oriented_tail_endpoints,
                     periodic_tail_value, root_derivative_ratio, select_language,
                     suffix_state)


def digits(string):
    return tuple(map(int, string))


ROOT = tuple(map(digits, ('32113', '4322')))
PERIODS = tuple(map(digits, ('131213', '313121')))
STEMS = tuple(map(digits, ('1312', '31')))
FORCED = tuple(word + (3, 3) for word in STEMS)
ZETA = (AA(13).sqrt() - 3) / 2
D = ZETA ** 2
P = QQ((758, 15515))
Q = QQ((1245, 3104))
TAIL_BOUNDS = QQ((1, 4)), QQ((4, 5))


def interval_product(a, b):
    return range_of(x * y for x, y in product(a, b))


def h(x, zeta):
    return (x - zeta) / (1 + zeta * x)


def check_departure_bounds():
    lo, hi = QQ((151, 500)), QQ((303, 1000))
    assert lo < ZETA < hi and D < QQ((23, 250))
    assert P <= h(QQ((5, 14)), hi) and h(QQ((4, 5)), lo) <= Q
    # These also give the forbidden stationary phase used in the obstruction.
    cap = QQ((23, 250))
    assert P > (cap + 2 * cap ** 2) * Q
    # Bounds used to exclude finite patterns in any Markov realization.
    assert 4 + QQ((6, 17)) + QQ((1, 5)) > QQ((566, 125))
    assert 4 + QQ((16, 53)) + QQ((3, 13)) > QQ((566, 125))
    assert 1 / (1 + 1 / (3 + QQ((5, 6)))) < QQ((4, 5))


@cache
def side_hull(side, extension):
    return tuple(map(AA, oriented_tail_endpoints(ROOT[side], extension)))


def check_cantor_family(field):
    anchors = tuple(side_hull(i, ())[0] for i in range(2))
    signs = (-1, 1)
    ratio = AA(root_derivative_ratio(*ROOT))
    weights = (AA(1), ratio)
    targets = tuple(evaluate_cf(word, ZETA) for word in STEMS)
    start = continuant_parameters(*ROOT)[:2]
    initial_box = tuple((value, value) for value in start)
    orbit_box = tuple(range_of((AA(evaluate_cf(word[::-1], value)),
                                AA(periodic_tail_value(word[::-1], field))))
                      for word, value in zip(PERIODS, start))
    for word, (lo, hi) in zip(PERIODS, orbit_box):
        assert lo <= evaluate_cf(word[::-1], lo) <= evaluate_cf(word[::-1], hi) <= hi
    all_shapes = tuple((min(r, lo), max(r, hi)) for r, (lo, hi) in zip(start, orbit_box))

    def difference(side, x, y, box):
        # Both reference quotients are monotone on the side's r interval.
        a, b = (range_of((1 + r * anchors[side]) / (1 + r * value) for r in box[side])
                for value in (x, y))
        return interval_product((signs[side] * (x - y) * weights[side],) * 2,
                                interval_product(a, b))

    def successors(side, word):
        return [word + (digit,) for digit in DIGITS
                if suffix_state(ROOT[side] + word + (digit,)) is not None]

    departure = []
    for i, word in enumerate(PERIODS):
        for k in range(len(word)):
            for u in successors(i, word[:k]):
                if u != word[:k + 1]:
                    departure.append(difference(i, side_hull(i, u)[0], anchors[i], all_shapes)[0])
    drift = [ref_scale(word, anchor, anchor, shape)
             for word, anchor, shape in zip(PERIODS, anchors, all_shapes)]
    ((step, upper_left), (right, upper_right)) = drift
    assert 0 < step == upper_left == right == upper_right < 1
    delta = sum(difference(i, targets[i], anchors[i], orbit_box)[1] for i in range(2))
    assert 0 < step * delta < min(departure)

    results = []
    for box in (initial_box, orbit_box):
        pending = [((), ())]
        visited = discarded = 0
        kept = []
        while pending:
            pair = pending.pop()
            visited += 1
            if visited > 2000:
                raise ValueError('Could not resolve the finite cylinder search')
            lo = hi = AA(0)
            widths = []
            for i, u in enumerate(pair):
                a, b = side_hull(i, u)
                lo += difference(i, a, targets[i], box)[0]
                hi += difference(i, b, targets[i], box)[1]
                widths.append(difference(i, b, a, box)[1])
            if lo > 0 or hi < 0:
                discarded += 1
                continue
            if all(u[:len(w)] == w for u, w in zip(pair, FORCED)):
                kept.append(pair)
                continue
            side = int(widths[1] > widths[0])
            for child in successors(side, pair[side]):
                pending.append((child, pair[1]) if side == 0 else (pair[0], child))
        assert kept == [FORCED]

        multipliers = [ref_scale(u, x, ZETA, shape) for u, x, shape in zip(FORCED, anchors, box)]
        ratio_at_zeta = map_ratio((ratio, ratio), *multipliers)
        assert Q / P < ratio_at_zeta[0] <= ratio_at_zeta[1] < P / (Q * D ** 2)
        shapes = [range_of(evaluate_cf(u[::-1], r) for r in sh) for u, sh in zip(FORCED, box)]
        # For fixed x, the correction is monotone in r. For fixed r, it is
        # monotone in x. Extremizing separately in both variables is safe.
        corrections = [range_of((1 + r * ZETA) * (1 + ZETA * x) / (1 + r * x)
                                 for r, x in product(sh, TAIL_BOUNDS)) for sh in shapes]
        (a, b), (c, d) = corrections
        effective = interval_product(ratio_at_zeta, (c / b, d / a))
        assert Q / P < effective[0] <= effective[1] < P / (Q * D ** 2)
        results.append({'visited': visited, 'discarded': discarded,
                        'ratio_at_zeta_decimal': list(map(float, ratio_at_zeta)),
                        'effective_ratio_decimal': list(map(float, effective))})
    return results


OUTER = QQ((20710678118654, 10 ** 14)), QQ((82842712474620, 10 ** 14))
FORBIDDEN_LOCAL = tuple({word for text in ('14', '24', '334')
                         for word in (digits(text), digits(text)[::-1])})


@cache
def unrestricted_hull(word):
    return range_of(evaluate_cf(word, x) for x in OUTER)


def check_global_markov_prefixes(lower_value, upper_value, prefixes):
    alphabet_minimum = (AA(2).sqrt() - 1) / 2
    assert OUTER[0] < alphabet_minimum and 4 * alphabet_minimum < OUTER[1]
    assert 4 < lower_value <= upper_value < QQ((566, 125))
    scale = 10 ** 25
    lower = QQ(((lower_value * scale).floor(), scale))
    upper = QQ(((upper_value * scale).ceil(), scale))
    forced_left, forced_right = prefixes
    pending = [(center, (), ()) for center in (3, 4)]
    counts = Counter()
    found = []
    while pending:
        center, a, b = pending.pop()
        counts['visited'] += 1
        core = a[::-1] + (center,) + b
        if any(core[i:i + len(w)] == w for w in FORBIDDEN_LOCAL
               for i in range(len(core) - len(w) + 1)):
            counts['forbidden'] += 1
            continue
        x, y = unrestricted_hull(a), unrestricted_hull(b)
        if center + x[1] + y[1] < lower or center + x[0] + y[0] > upper:
            counts['central'] += 1
            continue
        if any(digit >= 3 and i != len(a) and digit + unrestricted_hull(core[:i][::-1])[0]
               + unrestricted_hull(core[i + 1:])[0] > upper for i, digit in enumerate(core)):
            counts['noncentral'] += 1
            continue
        if center == 4 and any(u[:len(forced_left)] == forced_left
                               and v[:len(forced_right)] == forced_right
                               for u, v in ((a, b), (b, a))):
            found.append((''.join(map(str, a)), ''.join(map(str, b))))
            continue
        if len(a) + len(b) >= 48 or counts['visited'] >= 100_000:
            raise ValueError('Could not resolve the global finite prefix search')
        if x[1] - x[0] >= y[1] - y[0]:
            pending.extend((center, a + (digit,), b) for digit in (1, 2, 3, 4))
        else:
            pending.extend((center, a, b + (digit,)) for digit in (1, 2, 3, 4))
    assert found
    return {'counts': dict(counts), 'forced_prefixes': found}


def main():
    if not __debug__:
        raise RuntimeError('Run verification without -O')
    field = select_language('31313')
    check_departure_bounds()
    family = check_cantor_family(field)
    targets = [4 + sum(evaluate_cf(w + period * n + stem, ZETA)
                       for w, period, stem in zip(ROOT, PERIODS, STEMS))
               for n in (0, 1)]
    cf = (2221564096 + 283748 * AA(462).sqrt()) / 491993569
    assert cf < targets[1] < targets[0]
    # At the endpoint the greedy 31313-free minimum still minimizes when
    # digit 4 is allowed but 14 and 24 remain forbidden. Every maximizing
    # choice on these two extremal tails follows a 1 or a 2.
    for word, period in zip(ROOT, PERIODS):
        assert periodic_tail_value(period, field) == oriented_tail_endpoints(word)[0]
        previous_and_periods = word[-1:] + period * 2
        for j in range(2 * len(period)):
            if (len(word) + j) % 2 == 0:
                assert previous_and_periods[j] in (1, 2)
    assert 4 + sum(evaluate_cf(w, periodic_tail_value(p, field))
                   for w, p in zip(ROOT, PERIODS)) == cf
    forced_left = ROOT[0] + FORCED[0]
    endpoint_left = ROOT[0] + PERIODS[0] * 2
    for word in map(digits, ('313', '13131')):
        assert all(any(prefix[i:i + len(word)] == word for i in range(len(prefix) - len(word) + 1))
                   for prefix in (forced_left, endpoint_left))
    print(json.dumps({
        'uniform_within_31313_root': family,
        'global_near_endpoint': check_global_markov_prefixes(cf, targets[1], ROOT),
        'global_at_pivots': [{'target_decimal': float(t), **check_global_markov_prefixes(
                                t, t, tuple(a + w * n + u
                                            for a, w, u in zip(ROOT, PERIODS, FORCED)))}
                   for n, t in enumerate(targets)],
    }, indent=2))


if __name__ == '__main__':
    main()
