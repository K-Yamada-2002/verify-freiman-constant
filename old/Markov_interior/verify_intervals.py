"""Check M/L interval claims, assuming fixed-table closure is verified separately."""
import argparse
from fractions import Fraction
from functools import cache
from itertools import product
import json
from pathlib import Path

from sage.all import AA, QQ, continued_fraction
from sage.rings.continued_fraction import last_two_convergents

from prepare import (extremal_tail_cycle, format_tag, periodic_tail_value, prefix_state_key,
                     read_anchor, state_r_bounds, tail_endpoints)

HERE = Path(__file__).resolve().parent


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=HERE / 'certificates',
                        help='Directory containing roots, metadata, and adoption arrays')
    parser.add_argument('--output', type=Path, help='Save the interval-stage JSON report')
    return parser.parse_args()


def read_inputs(data, *, freiman_endpoint=False):
    """Return (roots, tables) loaded from the V2 certificate directory.

    Roots combines roots.json and ray.json. For example, one entry in
    roots['original']['rows'] is

        {'a': '3223131', 'b': '4313121', 'center': 4, 'band': ['7/8', '31/32'],
         'state_pair_id': 469, 'bin': 18, 'types': [29, 30]}

    Tables maps 'original', 'table' and 'endpoint' to 'meta'/'alive' dicts.
    Meta holds the decoded generation settings and ID labels. Alive is a
    bytes object, with 0 for excluded rows and 1 for adopted rows. Its
    row order is (left state, right state, ratio bin, relative interval type).
    For example, tables['original']['meta']['keys'][0] is [0, 0, [1, 1]].
    With freiman_endpoint=True, read only endpoint.* and ray.json.
    Both certificates supply concrete rows; none are synthesized from metadata.
    """
    # Every interval, including the one touching c_F, is explicit in the JSON.
    # For example, ray.json starts with pair 771, bin -8, type 32 at center 4.
    sources = [('ray.json', ('endpoint',))]
    if not freiman_endpoint:
        sources.insert(0, ('roots.json', ('original', 'table')))
    roots, tables = {'schema': 'markov_interior_roots_v2'}, {}
    for filename, names in sources:
        certificate = json.loads((data / filename).read_text())
        if certificate.get('schema') != 'markov_interior_roots_v2':
            raise ValueError('Expected V2 roots certificate: ' + filename)
        if filename == 'ray.json' and 'target' in certificate:
            roots['target'] = certificate['target']
        for name in names:
            roots[name] = certificate[name]
            meta = json.loads((data / (name + '.meta.json')).read_text())
            if meta.get('format') != format_tag(meta.get('dyadic_bits', 48)):
                raise ValueError('Expected V2 metadata: ' + name)
            if meta['language'] != roots[name]['language']:
                raise ValueError('Root and table languages differ: ' + name)
            tables[name] = {
                'meta': meta,
                'alive': (data / (name + '.alive.bin')).read_bytes(),
            }
    return roots, tables


def prefix_r(word):
    """Return the exact denominator ratio r = q_(n-1)/q_n for a finite word.

    The denominator ratio is the continued fraction of the reversed word.
    For '322', r=[0; 2, 2, 3]=7/17. For '431', r=[0; 1, 3, 4]=13/17.
    Sage evaluates the finite continued fraction as an exact rational.
    """
    return continued_fraction([0, *map(int, reversed(word))]).value()


def state_id(word, meta, index=None):
    """Return a prefix's state ID, checking a supplied ID instead of choosing one.

    Compute (matched forbidden-prefix length, parity, retained suffix),
    then find its position in meta['keys']. Fixed prefixes may contain 4.
    In the original table, '322' gives key [0, 1, [2, 2]] and ID 8,
    while '431' gives key [2, 1, [3, 1]] and ID 17.
    If index is supplied, its key must match. This keeps named states distinct:
    '3333' can match both named IDs 22 and 23 although their references differ.
    """
    forbidden_words = tuple(meta['language'].split(','))
    if not isinstance(word, str) or not word or any(digit not in '1234' for digit in word):
        raise ValueError(f'Invalid outward prefix: {word!r}')
    if any(bad in word for bad in forbidden_words):
        raise ValueError(f'Forbidden word in outward prefix: {word!r}')

    matched, parity, suffix = prefix_state_key(word, meta['memory'], forbidden_words)
    key = [matched, parity, list(map(int, suffix))]
    if index is not None:
        if type(index) is not int or not 0 <= index < len(meta['keys']):
            raise ValueError(f'Invalid state ID: {index!r}')
        if meta['keys'][index] != key:
            raise ValueError(f'State {index} key does not match prefix {word!r}: {key}')
        return index
    try:
        return meta['keys'].index(key)
    except ValueError as error:
        raise ValueError(f'No table state for prefix {word!r}: {key}') from error


def state_pair_ids(row, meta):
    """Decode the selected pair and check each prefix against its state key.

    For 24 states, pair 551 means (22,23): 551 = 22*24+23. Choose these
    exact IDs, even when an ordinary state has the same suffix key.
    """
    count = len(meta['keys'])
    pair = row['state_pair_id']
    if type(pair) is not int or not 0 <= pair < count**2:
        raise ValueError(f'Invalid state_pair_id: {pair!r}')
    left, right = divmod(pair, count)
    return state_id(row['a'], meta, left), state_id(row['b'], meta, right)


def state_parameters(index, meta):
    """Return the selected state's exact (r interval, derivative reference).

    Ordinary states use their suffix r range and lower-tail reference.
    Named states use additional_states, including point r intervals and
    rational or periodic references. null still selects the lower tail.
    Example: named '33' with r=['3/10','3/10'] and periodic anchor '3'
    returns ((3/10,3/10), [0;overline(3)]), not the ordinary suffix box.
    """
    if type(index) is not int or not 0 <= index < len(meta['keys']):
        raise ValueError(f'Invalid state ID: {index!r}')
    matched, parity, digits = meta['keys'][index]
    key = (matched, parity, ''.join(map(str, digits)))
    word = ''.join(map(str, meta['prototypes'][index]))
    forbidden = tuple(meta['language'].split(','))
    names = [name for name, state in meta.get('named_state_ids', {}).items() if state == index]
    if len(names) > 1:
        raise ValueError(f'Multiple named states use ID {index}')
    if not names and meta['keys'][index] in meta['keys'][:index]:
        raise ValueError(f'Missing named definition for state {index}')
    if names:
        record = meta['additional_states'][names[0]]
        if record['word'] != word:
            raise ValueError(f'Named state {index} prototype differs from its definition')
        r_bounds = tuple(map(QQ, record['r']))
        reference = read_anchor(record['anchor'])
        anchor = tail_endpoints(word, '', forbidden)[0] if reference is None else AA(reference)
    else:
        r_bounds = state_r_bounds(key, word)
        anchor = tail_endpoints(word, '', forbidden)[0]
    if len(r_bounds) != 2 or not 0 <= r_bounds[0] <= r_bounds[1] <= 1:
        raise ValueError(f'Invalid r interval for state {index}: {r_bounds}')
    if not 0 <= anchor <= 1:
        raise ValueError(f'Invalid derivative reference for state {index}: {anchor}')
    return r_bounds, anchor


def check_prefix_r(word, index, meta):
    """Check that a concrete word's r lies in the range of its identified state.

    Read the chosen state's interval, including a named state's explicit box.
    For '322', r=7/17 lies in state 8's [9/22, 14/33]. For '431',
    r=13/17 equals the lower bound of state 17's [13/17, 19/24].
    """
    (lower, upper), _ = state_parameters(index, meta)
    r = prefix_r(word)
    if not lower <= r <= upper:
        raise ValueError(f'Prefix {word!r} has r={r} outside state {index} range [{lower}, {upper}]')


def derivative_ratio(a, b, forbidden_words, *, left_anchor=None, right_anchor=None):
    """Return exact S = |F_b'(xi_b)| / |F_a'(xi_a)| for two concrete prefixes.

    Sage evaluates [0; word] to obtain its denominator q. Together with
    r=q_previous/q and the selected derivative reference xi,
    |F_word'(xi)| = 1 / (q*(1+r*xi))**2. Thus
    S = (q_a/q_b)**2 * ((1+r_a*xi_a)/(1+r_b*xi_b))**2.
    Omitted anchors keep the lower-tail convention. Explicit anchors change
    the normalization only; the physical prefix intervals stay the same.

    For a='322', b='431', and forbidden_words=('31313',), both q values
    are 17, r_a=7/17, r_b=13/17, and S is about 0.682309983966688.
    """
    q_a = continued_fraction([0, *map(int, a)]).value().denominator()
    q_b = continued_fraction([0, *map(int, b)]).value().denominator()
    r_a, r_b = prefix_r(a), prefix_r(b)
    xi_a = tail_endpoints(a, '', forbidden_words)[0] if left_anchor is None else left_anchor
    xi_b = tail_endpoints(b, '', forbidden_words)[0] if right_anchor is None else right_anchor
    correction = (1 + r_a * xi_a) / (1 + r_b * xi_b)
    return (q_a / q_b)**2 * correction**2


def check_ratio_bin(row, meta):
    """Check the concrete derivative ratio against the stored bin boundaries.

    Require low <= bin <= high and the bin's lower <= S <= upper.
    Refined tables use ratio_cuts[bin-low:bin-low+2]; otherwise use base powers.
    Example: cuts [2/3,3/4,1,5/4,3/2] and low=-1 give bin 1=[1,5/4].
    Both boundaries are included. For the '322'/'431' example, base=51/50
    and bin=-20 give [0.6729713331..., 0.6864307598...], containing S.
    A state_pair_id selects both references from metadata; without one,
    this standalone ratio check keeps the usual lower-tail references.
    All comparisons use exact rational and algebraic values.
    """
    label = row['bin']
    if type(label) is not int or not meta['low'] <= label <= meta['high']:
        raise ValueError(f'Ratio-bin label {label!r} is outside the table range')
    forbidden_words = tuple(meta['language'].split(','))
    left_anchor = right_anchor = None
    if 'state_pair_id' in row:
        left, right = state_pair_ids(row, meta)
        _, left_anchor = state_parameters(left, meta)
        _, right_anchor = state_parameters(right, meta)
    # Pair (22,23) can use periodic on the left and lower-tail on the right.
    # Even equal prefixes then generally give S != 1; use the selected anchors.
    scale = derivative_ratio(row['a'], row['b'], forbidden_words,
                             left_anchor=left_anchor, right_anchor=right_anchor)
    if 'ratio_cuts' in meta:
        cuts = list(map(QQ, meta['ratio_cuts']))
        if (len(cuts) != meta['high'] - meta['low'] + 2 or cuts[0] <= 0
                or any(a >= b for a, b in zip(cuts, cuts[1:]))):
            raise ValueError('Invalid explicit ratio cuts')
        offset = label - meta['low']
        lower, upper = cuts[offset:offset + 2]
    else:
        base = QQ(meta['base'])
        lower, upper = base**label, base**(label + 1)
    if not lower <= scale <= upper:
        raise ValueError(f'Derivative ratio S={scale} is outside bin {label} '
                         f'for a={row["a"]!r}, b={row["b"]!r}')


def check_adopted_types(row, table):
    """Check the selected adoption bytes and return their exact relative intervals.

    Call after checking state_pair_id and bin. With B ratio bins and T
    relative interval types, a type's byte offset is
    ((state_pair_id*B + bin-low)*T + type_id).

    For the original '322'/'431' row, state_pair_id=193, B=310, bin=-20,
    low=-155, and T=32. Type 3 is at offset 1918883. Its byte must be 1,
    and its relative interval is [1/16, 1/8]. Return one interval per type,
    in the order recorded in row['types'].
    """
    meta = table['meta']
    types = row['types']
    if not types or len(types) != len(set(types)):
        raise ValueError('Expected nonempty, distinct interval type IDs')
    bin_count = meta['high'] - meta['low'] + 1
    type_count = len(meta['bands'])
    if len(table['alive']) != len(meta['keys'])**2 * bin_count * type_count:
        raise ValueError('Invalid adoption-array size')
    admitted = []
    for kind in types:
        if type(kind) is not int or not 0 <= kind < type_count:
            raise ValueError(f'Invalid interval type ID: {kind!r}')
        # Locate the type within this state pair and ratio bin.
        # For the example above, ((193*310 + 135)*32 + 3) = 1918883.
        index = ((row['state_pair_id'] * bin_count + row['bin'] - meta['low']) * type_count + kind)
        if table['alive'][index] != 1:
            raise ValueError(f'Interval type {kind} is not adopted at byte offset {index}')
        admitted.append(tuple(map(QQ, meta['bands'][kind])))
    return admitted


def check_band_coverage(row, admitted):
    """Check that the adopted relative intervals cover the whole requested band.

    Parse band endpoints as exact rationals. Starting at its left end,
    extend coverage through overlapping or touching adopted intervals.
    A gap before reaching the right end rejects the certificate.

    The original '322'/'431' row requests [1/16, 7/8]. Types 3 through 27
    overlap to cover exactly that band. Type 3 is [1/16, 1/8], and the
    final type 27 is [13/16, 7/8].
    """
    lower, upper = map(QQ, row['band'])
    if not 0 <= lower < upper <= 1:
        raise ValueError(f'Invalid relative band: {row["band"]}')
    covered_to = lower
    for left, right in sorted(admitted):
        if left > covered_to:
            break
        covered_to = max(covered_to, right)
        if covered_to >= upper:
            return
    raise ValueError(f'Adopted interval types do not cover band {row["band"]}')


def prefix_interval(word, forbidden_words):
    """Return the exact minimum and maximum of [0; word, legal continuation].

    Find the eventually periodic continuation giving each endpoint.
    Prepend word to its nonrepeating part, then let periodic_tail_value()
    evaluate [0; word, preperiod, repeating period] using Sage's continued
    fraction. The lower/upper choice accounts for the word's parity.

    For word='322' and forbidden_words=('31313',), the result is about
    (0.2920527098, 0.2932939109). These are the bounds of all legal
    continuations; they do not assert that every value between occurs.
    """
    endpoints = []
    for lower in (True, False):
        preperiod, period = extremal_tail_cycle(word, forbidden_words, lower=lower)
        endpoints.append(periodic_tail_value(word + preperiod, period))
    return tuple(endpoints)


def row_interval(row, meta):
    """Convert a checked row's relative band to exact real endpoints.

    Call after checking the prefixes and band. If the two prefix intervals
    are [a_min, a_max] and [b_min, b_max], the parent bounds are
    L = center+a_min+b_min and U = center+a_max+b_max.
    A relative band [alpha, beta] then gives
    [L+alpha*(U-L), L+beta*(U-L)]. No rounding is performed.

    For a='322', b='431', center=4, and language '31313', the parent is
    approximately [4.525641147, 4.527819253]. Band [1/16, 7/8] gives
    [4.525777278, 4.527546990], or 81.25 percent of the parent width.
    The return value is a pair of exact Sage algebraic reals. Noncentral
    bounds still need checking before claiming a Markov-spectrum interval.
    """
    center = row['center']
    if type(center) is not int or center not in (3, 4, 5):
        raise ValueError(f'Invalid center digit: {center!r}')
    forbidden_words = tuple(meta['language'].split(','))
    a_min, a_max = prefix_interval(row['a'], forbidden_words)
    b_min, b_max = prefix_interval(row['b'], forbidden_words)
    lower, upper = center + a_min + b_min, center + a_max + b_max
    alpha, beta = map(QQ, row['band'])
    if not 0 <= alpha < beta <= 1:
        raise ValueError(f'Invalid relative band: {row["band"]}')
    return lower + alpha * (upper - lower), lower + beta * (upper - lower)


def continued_fraction_value(word, tail):
    """Evaluate F_word(tail) exactly, including word='' (the identity).

    F_word(t) = (p+p_previous*t)/(q+q_previous*t).
    For word='12', this gives (2+t)/(3+t).
    """
    p_previous, q_previous, p, q = last_two_convergents([0, *map(int, word)])
    return (p + p_previous * tail) / (q + q_previous * tail)


@cache
def legal_sequence_bound(forbidden_words):
    """Compute the exact local-value upper bound B for completely legal sequences.

    Enumerate every legal five-digit window. Its middle digit d gives
    d+[0; left, ...]+[0; right, ...]. Maximize each tail with the whole
    window as history, so forbidden words crossing d are respected.
    Palindromic forbidden words allow the same rule in both directions.

    Requires nonempty forbidden words that are five-digit palindromes
    over 1 and 3. The digit 2 guarantees a legal continuation always exists.

    Examples of the computed result:
        ('31313',)          -> 4*sqrt(462)/19, about 4.525091634
        ('31313', '13131') -> 4*sqrt(41667)/181, about 4.511048878
    The central fixed block may contain 4; B is used only for comparisons
    with legal bilateral sequences over digits 1, 2, 3.
    """
    if not forbidden_words or any(len(word) != 5 or word != word[::-1]
                                  or any(d not in '13' for d in word) for word in forbidden_words):
        raise ValueError('Expected five-digit forbidden palindromes over 1 and 3')
    values = []
    for digits in product('123', repeat=5):
        word = ''.join(digits)
        if any(bad in word for bad in forbidden_words):
            continue
        # Both fixed sides have length 2, so their maps are increasing.
        left_tail = max(tail_endpoints(word[::-1], '', forbidden_words))
        right_tail = max(tail_endpoints(word, '', forbidden_words))
        values.append(int(word[2])
                      + continued_fraction_value(word[:2][::-1], left_tail)
                      + continued_fraction_value(word[3:], right_tail))
    return max(values)


class NoncentralBounds:
    """Bound noncentral values using exact Sage algebraic tail extrema.

    Reuse prepare.py's periodic tails. No truncation length or numerical
    precision is needed: Sage evaluates and compares the extrema exactly.
    """

    def __init__(self, forbidden_words, *, backward=8):
        if (not forbidden_words
                or any(word != word[::-1] or '2' in word for word in forbidden_words)):
            raise ValueError('Noncentral bounds require palindromic forbidden words without 2')
        self.forbidden_words = forbidden_words
        self.memory = max(map(len, forbidden_words)) - 1
        if backward < self.memory:
            raise ValueError('Insufficient backward depth')
        self.backward = backward
        # Keep caches local to this language.
        self.tail_interval = cache(self.tail_interval)
        self.far_bound = cache(self.far_bound)

    def legal(self, word):
        return not any(bad in word for bad in self.forbidden_words)

    def tail_interval(self, history):
        """Return the exact min/max of [0; legal new digits after history].

        Sort by tail value, independently of the history's parity.
        These endpoints come from Sage's periodic continued fractions.
        """
        return tuple(sorted(tail_endpoints(history, '', self.forbidden_words)))

    def upper(self, prefix, history):
        """Bound [0; prefix, legal tail after history] from above.

        F_prefix decreases for odd length and increases for even length.
        History restricts the new digits; it is not part of prefix.
        """
        lower, upper = self.tail_interval(history[-self.memory:])
        tail = lower if len(prefix) % 2 else upper
        return continued_fraction_value(prefix, tail)

    def core_upper(self, a, b, center):
        """Bound every fixed-core position except the designated center.

        For a='322', b='431', center=4, the core is '2234431'.
        Skip its designated center (index 3), but check the other 4 at
        index 4. Both outer continuations range over all legal tails.
        """
        core = a[::-1] + str(center) + b
        return max(int(digit) + self.upper(core[:index][::-1], a)
                   + self.upper(core[index + 1:], b)
                   for index, digit in enumerate(core) if index != len(a))

    def far_bound(self):
        """Bound all positions farther than backward digits from the core.

        Only a digit 3 can exceed 4. Enumerate its legal backward windows;
        replace the more distant past by any t in [0, 1]. This includes
        every infinite past, rather than sampling finitely many sequences.
        """
        maximum, count = QQ(4), 0
        for digits in product('123', repeat=self.backward):
            past = ''.join(digits)
            if not self.legal(past + '3'):
                continue
            backward = max(continued_fraction_value(past[::-1], t) for t in (QQ(0), QQ(1)))
            maximum = max(maximum, 3 + backward + self.upper('', past + '3'))
            count += 1
        return maximum, count

    def finite_window_bound(self, a, b, center):
        """Bound the core, every near extension, and all remaining positions.

        Enumerate each side's legal extensions through distance backward.
        At a new digit 3, the inward prefix runs back through the center
        to the other side; the outward tail continues the new extension.
        For example, extending a='322' by '13' gives inward prefix
        '12234'+b at its new 3. Farther positions use far_bound().
        """
        far, windows = self.far_bound()
        theta = max(far, self.core_upper(a, b, center))
        count = 0
        for near, other in ((a, b), (b, a)):
            frontier = ['']
            for _ in range(self.backward):
                frontier = [extension + digit for extension in frontier for digit in '123'
                            if self.legal(near + extension + digit)]
                count += len(frontier)
                for extension in frontier:
                    if extension[-1] != '3':
                        continue  # Digits 1 and 2 give a value below 4.
                    inward = (near + extension[:-1])[::-1] + str(center) + other
                    if far >= QQ(9) / 2 and int(inward[0]) >= 2:
                        continue  # Value < 3+1/2+1=4.5, already covered.
                    value = 3 + self.upper(inward, other) + self.upper('', near + extension)
                    theta = max(theta, value)
        return {'theta': theta, 'method': 'finite_backward_windows',
                'far_windows': windows, 'near_prefixes': count}


def compatible_past_bound(a, b, center, forbidden_words):
    """Return the fixed-core bound if both boundary tests pass, else None.

    At each boundary, enclose the inward value coming through the fixed
    core. For every legal first four new digits v, require this whole
    range to lie between the legal extrema of a past following reverse(v).
    Compare exact Sage algebraic endpoints. A legal extremal past can then
    replace the inward value without decreasing any appended local value,
    so those values are at most B.

    Four-digit interfaces suffice (the forbidden length minus one).
    A failed containment returns None so the caller uses the finite-window
    method instead.
    """
    upper_bound_calculator = NoncentralBounds(forbidden_words)
    for near, other in ((a, b), (b, a)):
        prefix = near[::-1] + str(center) + other
        terminal = upper_bound_calculator.tail_interval(other[-upper_bound_calculator.memory:])
        past = sorted(continued_fraction_value(prefix, t) for t in terminal)
        has_continuation = False
        for digits in product('123', repeat=upper_bound_calculator.memory):
            first = ''.join(digits)
            if not upper_bound_calculator.legal(near + first):
                continue
            lower, upper = upper_bound_calculator.tail_interval(first[::-1])
            if not lower <= past[0] <= past[1] <= upper:
                return None
            has_continuation = True
        if not has_continuation:
            raise ValueError('No legal continuation at a core boundary')
    return upper_bound_calculator.core_upper(a, b, center)


def check_noncentral_bounds(roots, tables, intervals):
    """Retain only the part of each real interval above its noncentral bound.

    Return one dict per group with 'intervals' in row order, the exact
    'legal_upper_bound', and the ancestor 'upper_bound_records'.
    Each record contains a, b, center, theta, and the method used.
    Use the validated rows and exact intervals returned by check_rows().

    A bound for shorter prefixes also holds for their legal extensions:
    the latter allow fewer sequences and keep the same central position.
    For example, the bound for ('322', '431', 4) can also be used for
    ('3223131', '4313121', 4). Compute it once and reuse it.

    Replace [L, U] by [max(L, theta), U]. Reject an empty result. The
    finite-window alternative is a rigorous bound at every position,
    including positions beyond its enumerated backward depth.
    For ('322', '431', 4), theta=B is about 4.525091634, below the band's
    lower endpoint 4.525777278..., so that interval remains unchanged.
    """
    groups = {}
    for name in tables:
        forbidden = tuple(tables[name]['meta']['language'].split(','))
        legal_upper_bound = legal_sequence_bound(forbidden)
        upper_bound_calculator = NoncentralBounds(forbidden)
        rows = roots[name]['rows']
        if len(intervals[name]) != len(rows):
            raise ValueError('Expected one real interval per root row: ' + name)
        candidates = sorted({(row['a'], row['b'], row['center']) for row in rows},
                            key=lambda key: (len(key[0]) + len(key[1]), key))
        computed, retained = {}, []
        for row, (lower, upper) in zip(rows, intervals[name]):
            ancestor = next(key for key in candidates
                            if key[2] == row['center']
                            and row['a'].startswith(key[0])
                            and all(d in '123' for d in row['a'][len(key[0]):])
                            and row['b'].startswith(key[1])
                            and all(d in '123' for d in row['b'][len(key[1]):]))
            if ancestor not in computed:
                a, b, center = ancestor
                core_upper = compatible_past_bound(a, b, center, forbidden)
                if core_upper is None:
                    result = upper_bound_calculator.finite_window_bound(a, b, center)
                else:
                    result = {'theta': max(legal_upper_bound, core_upper),
                              'method': 'compatible_past', 'core_upper': core_upper}
                computed[ancestor] = {'a': a, 'b': b, 'center': center, **result}
            theta = computed[ancestor]['theta']
            lower = max(lower, theta)
            if lower >= upper:
                raise ValueError(f'Noncentral bound leaves no interval for {name}: '
                                 f'a={row["a"]!r}, b={row["b"]!r}')
            retained.append((lower, upper))
        groups[name] = {'intervals': retained, 'legal_upper_bound': legal_upper_bound,
                        'upper_bound_records': list(computed.values())}
    return groups


def merge_intervals(intervals):
    """Return the union as sorted, disjoint closed intervals, without rounding.

    Merge overlaps and shared endpoints, but preserve gaps. For example,
    [(4, 5), (1, 3), (2, 4), (6, 7)] becomes [(1, 5), (6, 7)].
    Endpoints are compared exactly, so even a gap of 10**(-100) remains.
    Input intervals must have lower < upper; an empty list returns [].
    """
    merged = []
    for lower, upper in sorted(intervals):
        if lower >= upper:
            raise ValueError('Expected an interval with lower < upper')
        if merged and lower <= merged[-1][1]:
            merged[-1] = merged[-1][0], max(merged[-1][1], upper)
        else:
            merged.append((lower, upper))
    return merged


def check_lagrange_inclusion(intervals, legal_upper_bound):
    """Keep the exact M intervals and check a nonnegative gluing margin for L.

    The preceding M realizations have legal tails outside a finite core.
    Require margin=min(lower-B)>=0, without changing either endpoint.
    For each target x, copy growing centered blocks, separated by 2s.
    No forbidden word contains 2, so joins outside the cores remain legal.
    Bounded offsets from the nearest copied center have a subsequence at
    fixed offset; its values converge to an original local value <= x.
    At distances tending to infinity, every fixed window is eventually
    legal, so limsup <= B <= x. Equality x=B is allowed too.
    The copied centers converge to x themselves.

    For [c_F,6] and B=4*sqrt(462)/19, the margin is about 0.002737932.
    Keep c_F exactly; rounding it to 4.52782957 would lose the left end.
    Return lagrange_intervals and gluing_margin.
    """
    if not intervals:
        raise ValueError('No intervals for Lagrange inclusion')
    lagrange_intervals = list(intervals)
    if any(lower >= upper for lower, upper in lagrange_intervals):
        raise ValueError('Expected an interval with lower < upper')
    margin = min(lower - legal_upper_bound for lower, _ in lagrange_intervals)
    if margin < 0:
        raise ValueError('Lagrange intervals must lie at or above the legal upper bound')
    return {'lagrange_intervals': lagrange_intervals, 'gluing_margin': margin}


def check_target_intervals(groups, *, freiman_endpoint=False, target_upper=None):
    """Check the requested targets against the verified interval groups.

    Call after table replay, the common M checks, and Lagrange gluing.
    All groups keep exact algebraic endpoints. The below-c_F targets
    return their requested decimal endpoints as strings. The original
    target uses only its own family; the other two may use both.

    For example, merging both families covers [4.52173315,4.52762938].
    Both target endpoints are included, and the upper end is below c_F.
    The Freiman target uses the same exact L intervals:
    [c_F,U] passes, while [c_F+10^-12,U] fails even if decimals look equal.
    """
    # c_F = (2221564096 + 283748*sqrt(462))/491993569, about 4.527829566.
    freiman_constant = (2221564096 + 283748 * AA(462).sqrt()) / 491993569
    if freiman_endpoint:
        available = merge_intervals(interval for group in groups.values()
                                   for interval in group['lagrange_intervals'])
        if target_upper is not None:
            if target_upper <= freiman_constant:
                raise ValueError('The Freiman target must have positive width')
            # Example: a component [c_F,6.0289...] covers the closed target [c_F,6].
            # Even a tiny internal gap leaves separate components and fails here.
            if not any(lower <= freiman_constant < target_upper <= upper for lower, upper in available):
                raise ValueError('The Freiman target interval is not fully covered')
            return [{'name': 'freiman_segment', 'interval': (freiman_constant, target_upper),
                     'in_M': True, 'in_L': True}]
        for lower, upper in available:
            if lower == freiman_constant:
                return [{'name': 'freiman_endpoint', 'interval': (lower, upper),
                         'in_M': True, 'in_L': True, 'left_endpoint_equals_cF': True}]
        raise ValueError('Target interval must start exactly at c_F')
    combined = merge_intervals(interval for group in groups.values()
                               for interval in group['lagrange_intervals'])
    targets = [
        ('original_paper', '4.52578', '4.52754', groups['original']['lagrange_intervals']),
        ('extended_component', '4.52173315', '4.52762938', combined),
        ('lower_interval', '4.51104888', '4.52', combined),
    ]
    claims = []
    for name, a, b, available in targets:
        # Parse decimal strings exactly: '4.52' becomes 113/25.
        lower, upper = (QQ(Fraction(value)) for value in (a, b))
        if not lower < upper:
            raise ValueError(f'Invalid target interval: {name}')
        if not upper < freiman_constant:
            raise ValueError(f'Target interval is not strictly below Freiman constant: {name}')
        # A merged component must contain both endpoints, hence every point between.
        if not any(left <= lower and upper <= right for left, right in available):
            raise ValueError(f'Target interval is not fully covered: {name}')
        claims.append({'name': name, 'interval': [a, b], 'in_M': True, 'in_L': True,
                       'below_freiman_constant': True})
    return claims


def check_row(row, table, *, entrances=()):
    """Check a concrete row and return its exact central-value interval [L,U].

    Both ordinary and named states use these checks. For '322'/'431',
    pair 193 selects states 8/17 with 22 states, and types 3..27 cover [1/16,7/8].
    The result is about [4.525777278,4.527546990]. Noncentral bounds are
    applied afterwards; they may raise L.
    """
    meta = table['meta']
    if 'entrance' in row:
        index = row['entrance']
        if type(index) is not int or not 0 <= index < len(entrances):
            raise ValueError('Invalid entrance ID')
        entry = entrances[index]
        if any(row[key] != entry[key] for key in ('a', 'b', 'band')):
            raise ValueError('Entrance definition differs from its parent row')
        for key in ('a', 'b'):
            state_id(row[key], meta)  # Check the parent's word, not its r box.
        parent = row_interval(row, meta)
        covered = []
        for child in entry['children']:
            words = child['append']
            if (not isinstance(words, list) or len(words) != 2 or not any(words)
                    or any(not isinstance(word, str) or any(d not in '123' for d in word) for word in words)):
                raise ValueError('Entrance appends must be two words in digits 1-3, not both empty')
            if any(child[key] != row[key]+word for key, word in zip(('a', 'b'), words)):
                raise ValueError('Entrance child prefixes do not match their appends')
            if child.get('center', row['center']) != row['center']:
                raise ValueError('Entrance child has a different center')
            # '313'/'313' + '11'/'12' uses the same direct-row checks at the
            # parent's center. Exact child intervals must cover the whole parent.
            covered.append(check_row(dict(child, center=row['center']), table, entrances=entrances))
        if not any(lower <= parent[0] and parent[1] <= upper for lower, upper in merge_intervals(covered)):
            raise ValueError('Entrance children do not cover the parent interval')
        return parent
    # Decode left*S+right and check the selected keys and exact r values.
    left, right = state_pair_ids(row, meta)
    check_prefix_r(row['a'], left, meta)
    check_prefix_r(row['b'], right, meta)
    # Check S in its closed bin, then join adopted bands to cover row['band'].
    check_ratio_bin(row, meta)
    check_band_coverage(row, check_adopted_types(row, table))
    return row_interval(row, meta)


def check_rows(roots, tables):
    """Return one exact central interval per row, grouped in input order.

    Example: {'original': {'rows': [row]}} gives {'original': [(L,U)]}.
    Group names may also be 'endpoint'; every row uses check_row().
    """
    # Tables select the interval groups; roots may also contain a schema label.
    return {name: [check_row(row, table, entrances=roots[name].get('entrances', ())) for row in roots[name]['rows']]
            for name, table in tables.items()}


def check_markov_intervals(roots, tables):
    """Use the same row and noncentral checks for every M interval group.

    A central interval [L,U] and a bound theta give [max(L,theta),U].
    For example, [4.52,4.54] with theta=4.53 retains [4.53,4.54].
    Keep exact endpoints and merge overlaps. Fixed-table closure must
    already have been checked; Lagrange gluing and target checks follow.
    """
    groups = check_noncentral_bounds(roots, tables, check_rows(roots, tables))
    for group in groups.values():
        group['merged_intervals'] = merge_intervals(group['intervals'])
    return groups


def serialize_exact(value):
    """Convert a report to JSON types without approximating Sage numbers.

    For example, sqrt(2) becomes 'sqrt(2)', and (1/3, 1/2) becomes
    ['1/3', '1/2']. Counts and Boolean flags remain JSON numbers and flags.
    """
    if isinstance(value, dict):
        return {key: serialize_exact(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serialize_exact(item) for item in value]
    if value is None or isinstance(value, (str, int)):
        return value
    return str(AA(value).radical_expression())


def verify_intervals(data, *, freiman_endpoint=False):
    """Run interval checks and return a JSON-ready report after fixed-table replay.

    This stage does not replay the tables itself; verify.py must do that.
    Successful interval checks alone therefore remain conditional on closure.
    """
    roots, tables = read_inputs(data, freiman_endpoint=freiman_endpoint)
    groups = check_markov_intervals(roots, tables)
    for group in groups.values():
        # The same gluing check keeps all endpoints, including c_F, exact.
        group.update(check_lagrange_inclusion(group['merged_intervals'],
                                              group['legal_upper_bound']))
    target_upper = None
    if 'target' in roots:
        target = roots['target']
        if not isinstance(target, list) or len(target) != 2 or target[0] != 'c_F' or type(target[1]) not in (str, int):
            raise ValueError('Expected an exact target [c_F, rational upper end]')
        target_upper = QQ(Fraction(target[1]))
    claims = []
    if not freiman_endpoint:
        # Keep the three below-c_F claims tied to their original families.
        ordinary = {name: groups[name] for name in ('original', 'table')}
        claims.extend(check_target_intervals(ordinary))
    # Example: endpoint's exact L component [c_F,6.0289...] covers [c_F,6].
    claims.extend(check_target_intervals({'endpoint': groups['endpoint']},
                                        freiman_endpoint=True, target_upper=target_upper))
    combined = merge_intervals(interval for group in groups.values()
                               for interval in group['lagrange_intervals'])
    group_reports = {}
    for name, group in groups.items():
        # Keep merged results and a row count instead of repeating every row interval.
        group_reports[name] = {key: value for key, value in group.items() if key != 'intervals'}
        group_reports[name]['language'] = tables[name]['meta']['language']
        group_reports[name]['row_count'] = len(group['intervals'])
        if name == 'endpoint':
            group_reports[name]['rows'] = roots[name]['rows']
    return serialize_exact({
        'passed': True,
        'scope': 'Interval checks conditional on fixed-table closure',
        'requires_fixed_table_replay': True,
        'proof_basis': 'Finite checks plus shrinking-cylinder, noncentral bounds, and block-gluing arguments',
        'claims': claims,
        'groups': group_reports,
        'combined_intervals': combined,
    })


if __name__ == '__main__':
    # Print the interval-stage report, and optionally save the same JSON:
    #   sage -python -B Markov_interior/verify_intervals.py --output /tmp/intervals.json
    # For example, original reports 36 rows, 5 merged intervals, and gluing margin 0.
    args = parse_args()
    report = verify_intervals(args.data.resolve())
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
