"""Write exact numeric input and JSON labels. Run with SageMath's Python."""
import argparse
from contextlib import ExitStack
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from io import StringIO
from itertools import product
import json
from math import ceil, floor
from pathlib import Path

DENOMINATOR = 1 << 48
DIGITS = '123'
UNRESTRICTED = 0
REQUIRE_BRANCH = 1


def format_tag(bits):
    """Identify the denominator in the header: 48 uses V2, 56 uses V2_D56."""
    if type(bits) is not int or bits not in (48, 56):
        raise ValueError('Dyadic precision must be 48 or 56 bits')
    return 'FREIMAN_DYADIC_GRAPH_V2' + ('_D56' if bits == 56 else '')


@dataclass(frozen=True)
class State:
    id: int
    name: str | None
    key: tuple
    word: str
    r_bounds: tuple
    anchor: object
    anchor_record: object = None  # Exact JSON reference for a named state.


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parent / 'out/table',
                        help='Output prefix for .dat and .meta.json files')
    parser.add_argument('--forbidden', choices=('313', '31313', '31313,13131'),
                        default='31313,13131', help='Forbidden words in continued-fraction tails')
    parser.add_argument('--memory', type=int, default=2,
                        help='Trailing digits retained in each state')
    parser.add_argument('--states', type=Path,
                        help='JSON states and optional rows defining extra ratio cuts and bands')
    parser.add_argument('--bits', type=int, choices=(48, 56), default=48,
                        help='Dyadic denominator 2^bits; default 48 preserves the saved inputs')
    parser.add_argument('--length', type=int, default=3,
                        help='Maximum total extension length in ordinary pairs')
    parser.add_argument('--lower-tail-depth', type=int, default=0,
                        help='Maximum extension length per side along the minimizing tail')
    parser.add_argument('--local-successors', action='store_true',
                        help='Restrict each named state pair to its own listed successors')
    parser.add_argument('--macro', action='store_true',
                        help='Include the original six-digit periodic extension pairs')
    parser.add_argument('--grid', type=int, default=32,
                        help='Power-of-two subdivision count for relative intervals')
    parser.add_argument('--base', default='51/50',
                        help='Derivative-ratio grid base as a fraction or decimal')
    parser.add_argument('--low', type=int, default=-140,
                        help='First ratio-bin exponent, inclusive')
    parser.add_argument('--high', type=int, default=140,
                        help='Last ratio-bin exponent, inclusive')
    args = parser.parse_args()
    if args.grid < 2 or (1 << args.bits) % args.grid != 0:
        parser.error(f'--grid must be a power of two from 2 through 2^{args.bits}')
    if args.memory < 2 or args.length < 1 or args.lower_tail_depth < 0:
        parser.error('Require --memory >= 2, --length >= 1, and --lower-tail-depth >= 0')
    if args.macro and args.forbidden != '31313':
        parser.error('--macro requires --forbidden 31313')
    try:
        args.base = Fraction(args.base)
    except (ValueError, ZeroDivisionError):
        parser.error('--base must be a fraction or decimal')
    if args.base <= 1:
        parser.error('--base must be greater than 1')
    if args.low > args.high:
        parser.error('--low must be at most --high')
    return args


def prefix_state_key(word, memory, forbidden_words):
    """Return (matched-prefix length, parity, retained suffix) for a legal word.

    With the default language and memory=2, '12' gives (0, 0, '12'),
    and appending '1' gives (1, 1, '21').
    """
    proper_prefixes = {bad[:i] for bad in forbidden_words for i in range(1, len(bad))}
    matched = max((len(p) for p in proper_prefixes if word.endswith(p)), default=0)
    return matched, len(word) % 2, word[-memory:]


def representative_prefixes(memory, forbidden_words):
    """Return a dict mapping each state key to a representative digit string.

    The key is (match_length, parity, suffix). Match length counts the
    longest suffix that matches the start of a forbidden word. Parity is
    0 for even lengths and 1 for odd. Suffix stores the last memory digits.

    For memory=2 and forbidden words 31313 and 13131, the result includes

        {(0, 0, '22'): '22', (4, 0, '31'): '3131'}

    Both '22' and '1122' share the first key. Words are visited by length,
    then lexicographically, so '22' is kept. Extension IDs depend on this
    discovery order.
    """
    max_length = max(memory + 1, max(map(len, forbidden_words)))
    representatives = {}
    for length in range(memory, max_length + 1):
        for digits in product(DIGITS, repeat=length):
            word = ''.join(digits)
            if any(bad in word for bad in forbidden_words):
                continue
            state = prefix_state_key(word, memory, forbidden_words)
            representatives.setdefault(state, word)
    return representatives


def extremal_tail_cycle(word, forbidden_words, *, lower):
    """Return (preperiod, period) of the tail attaining the chosen endpoint.

    For the lower endpoint, start with the largest legal digit after an
    even-length word and the smallest after an odd-length word. Reverse
    that choice for the upper endpoint. Alternate thereafter because each
    map x -> 1/(digit + x) reverses order. Any legal choice can continue
    with 2s. Repeating the suffix and digit order starts a cycle.
    """
    context_length = max(map(len, forbidden_words)) - 1
    suffix = word[-context_length:]
    prefer_largest = lower if len(word) % 2 == 0 else not lower
    digits = []
    seen = {}
    while (suffix, prefer_largest) not in seen:
        seen[suffix, prefer_largest] = len(digits)
        digit_order = DIGITS[::-1] if prefer_largest else DIGITS
        digit = next(d for d in digit_order if not (suffix + d).endswith(forbidden_words))
        digits.append(digit)
        suffix = (suffix + digit)[-context_length:]
        prefer_largest = not prefer_largest
    start = seen[suffix, prefer_largest]
    return ''.join(digits[:start]), ''.join(digits[start:])


def lower_tail_prefix(word, length, forbidden_words):
    """Return the first length digits of the tail giving the lower endpoint."""
    preperiod, period = extremal_tail_cycle(word, forbidden_words, lower=True)
    return (preperiod + period * (length // len(period) + 1))[:length]


def candidate_extensions(args, representatives, forbidden_words):
    """Return (words, pairs), the extensions and combinations to try.

    The inputs are the CLI settings, the state-to-word dict from
    representative_prefixes(), and a tuple of forbidden digit strings.

    A pair (left_id, right_id, flag) tells the checker to append
    words[left_id] to the current left word and words[right_id] to the
    current right word. An empty string appends zero digits. The flag
    controls where the pair can be tried.

    Flag 0 makes the pair a candidate wherever both appends are legal.
    Flag 1 adds a test on each side. Take the infinite continuation of
    the current word that gives the smallest continued-fraction value.
    The digits being appended must match that continuation through the
    next-to-last digit of the extension. For example, after '22' the
    minimizing continuation starts with '31312' in the default language.
    Appending '312' passes the branch test because its first two digits
    are '31'.

    With --length 2, --lower-tail-depth 0, and --macro disabled, the first
    list is

        ['', '1', '2', '3', '11', '12', '13', '21', '22', '23', '31', '32', '33']

    The second list contains 33 pairs. For example, (0, 4, 0) appends '11'
    on the right only, and (1, 2, 0) appends '1' on the left and '2' on
    the right. Both pairs append two digits in total.

    Register ordinary words first, by length and then lexicographically.
    Their pairs append 1 through --length digits in total. Next register
    optional macro rotations and then branch words.
    --lower-tail-depth sets the maximum length of the extra branch words.
    For a tail starting with '313' and depth 3, the length-three choices
    are '311', '312', and '313'. A value of 0 skips these additions. Pair
    words of equal length up to this depth, unless the pair is already
    unrestricted.
    """
    word_ids = {}

    def register(word):
        return word_ids.setdefault(word, len(word_ids))

    for length in range(args.length + 1):
        for digits in product(DIGITS, repeat=length):
            register(''.join(digits))
    pairs = {(i, j, UNRESTRICTED) for (u, i), (v, j) in product(word_ids.items(), repeat=2)
             if 0 < len(u) + len(v) <= args.length}

    if args.macro:
        period = '131213'
        rotation_ids = [register(period[i:] + period[:i]) for i in range(len(period))]
        pairs.update((i, j, UNRESTRICTED) for i, j in product(rotation_ids, repeat=2))

    for word in representatives.values():
        tail = lower_tail_prefix(word, args.lower_tail_depth, forbidden_words)
        for offset in range(args.lower_tail_depth):
            for digit in DIGITS:
                register(tail[:offset] + digit)

    unrestricted = {(i, j) for i, j, _ in pairs}
    pairs.update((i, j, REQUIRE_BRANCH) for (u, i), (v, j) in product(word_ids.items(), repeat=2)
                 if 0 < len(u) == len(v) <= args.lower_tail_depth and (i, j) not in unrestricted)

    return list(word_ids), sorted(pairs)


def extension_r_bounds(r_bounds, extension):
    """Return the exact r image after appending the extension.

    Each digit d sends [lo, hi] to [1/(d+hi), 1/(d+lo)].
    Example: appending '1' to [5/14,9/23] gives [23/32,14/19].
    """
    lower, upper = r_bounds
    for digit in map(int, extension):
        lower, upper = 1 / (digit + upper), 1 / (digit + lower)
    return lower, upper


def make_candidate_register(words, targets):
    """Return register(word, target), updating the supplied lists in place.

    Reuse IDs by (word, target); append both lists only for a new candidate.
    Example: with words=['','33'] and targets=[None,None], registering
    ('33',22) returns ID 2. Repeating it returns 2 without appending;
    ('33',None) still returns the original ID 1.
    """
    candidate_ids = {(word, target): i for i, (word, target) in enumerate(zip(words, targets))}

    def register(word, target):
        candidate = (word, target)
        if candidate not in candidate_ids:
            candidate_ids[candidate] = len(words)
            words.append(word)
            targets.append(target)
        return candidate_ids[candidate]

    return register


def expand_transition_candidates(states, words, pairs, forbidden_words):
    """Return (words, pairs, targets), adding alternative destination IDs.

    Keep every original word ID. Its target is None: stay in the same state
    for the empty word, otherwise enter the ordinary suffix state.
    Append a slot (word, target ID) for each other reachable destination.
    A destination must have the resulting suffix key and contain the whole
    r image. References may differ; the writer computes their scale later.

    Example: if '33' has ID 12 and periodic state 22 is reachable, append
    another '33' with target 22. One slot can serve several parent states;
    parents whose r image does not fit write -1 in that slot.
    Expand each original pair only among variants of those same two words.
    Thus (12,12,0) also permits the periodic/periodic choice, but no new
    digit strings or branch permissions are introduced.
    """
    targets = [None] * len(words)
    if all(state.name is None for state in states):
        return words, pairs, targets

    states_by_key = {}
    ordinary_ids = {}
    for state in states:
        states_by_key.setdefault(state.key, []).append(state)
        if state.name is None:
            ordinary_ids[state.key] = state.id

    alternatives = set()
    for parent in states:
        for word_id, extension in enumerate(words):
            word = parent.word + extension
            if any(bad in word for bad in forbidden_words):
                continue
            key = prefix_state_key(word, len(parent.key[2]), forbidden_words)
            default_id = ordinary_ids[key] if extension else parent.id
            lower, upper = extension_r_bounds(parent.r_bounds, extension)
            for child in states_by_key[key]:
                if child.id != default_id and child.r_bounds[0] <= lower <= upper <= child.r_bounds[1]:
                    alternatives.add((word_id, child.id))

    # Preserve the old IDs, then append variants in (word ID, state ID) order.
    # The words list can now contain repeated strings with different targets.
    expanded_words = list(words)
    register = make_candidate_register(expanded_words, targets)
    variants = [[i] for i in range(len(words))]
    for word_id, child_id in sorted(alternatives):
        variants[word_id].append(register(words[word_id], child_id))
    extra_pairs = {(i, j, flag) for left, right, flag in pairs
                   for i, j in product(variants[left], variants[right])
                   if (i, j) != (left, right)}
    return expanded_words, list(pairs) + sorted(extra_pairs), targets


def register_successors(states, words, pairs, targets, rows, forbidden_words, *, sources=None):
    """Return (words, pairs, targets) with the rows' successor choices added.

    Reuse candidate IDs by (appended word, target); None means the usual
    destination: self for '', otherwise the ordinary suffix state. A named
    target selects that exact state. {'ordinary': True} explicitly selects
    the ordinary suffix state, including for an empty extension.
    Check legality, suffix key, and the
    whole r image for the parent named in the row before registering it.

    Example: starting with words ['', '1', '2', '3'] and default targets,
    {'append': ['31','321']} adds IDs 4 and 5 and pair (4,5,0). The pair
    writer emits '4 5 0'; the state writer computes the seven-integer
    transition record for each side. A named '33' target reuses its existing
    candidate ID when available. All original candidate and pair IDs stay.
    Explicit pairs use flag 0; their lengths need not satisfy --length.
    Normally candidates are shared. With sources, each explicit slot
    belongs to a single parent, even for the same word and target.
    """
    words, pairs, targets = list(words), list(pairs), list(targets)
    register = make_candidate_register(words, targets)
    local_ids = {}
    if sources is not None:
        if not rows or any(not row.get('successors') for row in rows):
            raise ValueError('Local successors require a nonempty list for each row')
        if len({tuple(row['states']) for row in rows}) != len(rows):
            raise ValueError('Local successors require distinct parent state pairs')
    pair_set = set(pairs)
    named_states = {state.name: state for state in states if state.name is not None}
    ordinary_states = {state.key: state for state in states if state.name is None}
    for row in rows:
        parents = [named_states[name] for name in row['states']]
        for move in row.get('successors', []):
            choices = []
            for parent, extension, destination in zip(parents, move['append'],
                                                      move.get('states', [None, None]), strict=True):
                word = parent.word + extension
                if any(bad in word for bad in forbidden_words):
                    raise ValueError(f'Illegal successor: {parent.name!r} + {extension!r}')
                key = prefix_state_key(word, len(parent.key[2]), forbidden_words)
                if destination is None:
                    child = parent if not extension else ordinary_states[key]
                elif isinstance(destination, dict):
                    # {'append': ['1',''], 'states': [None, {'ordinary': True}]}
                    # sends the unchanged right prefix to its ordinary state.
                    # Its r interval must fit and its reference may change.
                    child = ordinary_states[key]
                else:
                    child = named_states[destination]
                if child.key != key:
                    raise ValueError(f'Successor target has the wrong key: {parent.name!r} + {extension!r} -> {destination!r}')
                lower, upper = extension_r_bounds(parent.r_bounds, extension)
                if not child.r_bounds[0] <= lower <= upper <= child.r_bounds[1]:
                    raise ValueError(f'Successor r image does not fit: {parent.name!r} + {extension!r} -> {destination!r}')
                target = None if destination is None else child.id
                if sources is None:
                    choices.append(register(extension, target))
                else:
                    slot = parent.id, extension, target
                    if slot not in local_ids:
                        local_ids[slot] = len(words)
                        words.append(extension)
                        targets.append(target)
                        sources.append(parent.id)
                    choices.append(local_ids[slot])
            pair = (*choices, UNRESTRICTED)
            if pair not in pair_set:
                pairs.append(pair)
                pair_set.add(pair)
    return words, pairs, targets


def build_grids(args, rows):
    """Return exact (ratio_cuts, bands), extending the ordinary grids.

    Keep the original bands in ID order and append each new band once.
    Sort and deduplicate ratio cuts. Each row's ratio must fit the original
    outer cuts. Example: base=3/2, low=-1, high=0 starts with [2/3,1,3/2];
    a row ratio [3/4,5/4] gives [2/3,3/4,1,5/4,3/2]. Its band
    [21/128,23/128] is appended unless that exact band already exists.
    """
    cuts = [args.base**k for k in range(args.low, args.high + 2)]
    bands = [(Fraction(0), Fraction(1))]
    bands += [(Fraction(i, args.grid), Fraction(i + 2, args.grid))
              for i in range(args.grid - 1)]
    lower, upper = cuts[0], cuts[-1]
    for row in rows:
        if not lower <= row['ratio'][0] < row['ratio'][1] <= upper:
            raise ValueError(f'Row ratio is outside the base grid: {row["ratio"]}')
        cuts.extend(row['ratio'])
        if row['band'] not in bands:
            bands.append(row['band'])
    return sorted(set(cuts)), bands


def write_header(output, args, *, state_count, extension_count, pair_count, bin_count, type_count):
    """Write one ASCII header line to the open .dat file.

    The fields appear in this order, followed by a newline.

        FREIMAN_DYADIC_GRAPH_V2 S E L H T P

    S counts the prefix states available on either side.
    The format tag gains _D56 when --bits 56 selects denominator 2^56.
    E counts the transition candidates, including the empty word at ID 0.
    The same word may have several IDs selecting different destinations.
    L is --low; H=L+bin_count-1. These are inclusive bin labels.
    Without added cuts they are the usual exponents, and bin k runs from
    base**k to base**(k+1). T counts all bands, including added ones.
    P counts the pairs of left and right candidate IDs.
    """
    header = (
        format_tag(DENOMINATOR.bit_length() - 1),
        state_count,
        extension_count,
        args.low,
        args.low + bin_count - 1,
        type_count,
        pair_count,
    )
    output.write(' '.join(map(str, header)) + '\n')


def write_relative_intervals(output, bands):
    """Write the exact bands immediately after the header, in type-ID order.

    In a parent interval [a, b], a relative interval [p, q] selects
    [a + p*(b-a), a + q*(b-a)]. Each line stores the two numerators over
    DENOMINATOR. Endpoints must be exactly representable; do not round a band.
    At the default 48 bits, [21/128,23/128] writes
    '46179488366592 50577534877696'.
    """
    for lower, upper in bands:
        scaled = (DENOMINATOR * lower, DENOMINATOR * upper)
        if any(value.denominator != 1 for value in scaled):
            raise ValueError(f'Band endpoints must be multiples of 1/{DENOMINATOR}: {(lower, upper)}')
        output.write(f'{int(scaled[0])} {int(scaled[1])}\n')


def write_extension_pairs(output, pairs):
    """Write one line per pair, after the relative intervals.

    Each line has the left extension ID, right extension ID, and flag,
    separated by spaces. IDs are zero-based positions in the shared candidate
    list. For example, '0 1 0' appends nothing on the left and the digit 1
    on the right. Flag 0 imposes no branch condition. Flag 1 requires both
    one-sided transitions to be eligible for the extremal branch.
    """
    for left, right, flag in pairs:
        output.write(f'{left} {right} {flag}\n')


def write_ratio_cuts(output, cuts):
    """Write the boundaries of the derivative-ratio bins after the pairs.

    Write one line per exact cut, including boundaries inserted from rows.
    For base=3/2 and exponents -1 through 0, the original cuts are
    2/3, 1, 3/2. A row ratio [3/4,5/4] inserts two more lines.

    Each line encloses one boundary using two numerators over DENOMINATOR.
    Multiply the exact rational boundary by DENOMINATOR, then take its
    floor and ceiling. The two numerators coincide for an exact cut.
    """
    for cut in cuts:
        scaled = DENOMINATOR * cut
        output.write(f'{floor(scaled)} {ceil(scaled)}\n')


@cache
def periodic_tail_value(preperiod, period):
    """Evaluate [0; preperiod, repeating period] as an exact algebraic real."""
    from sage.all import AA, continued_fraction

    initial = (0, *map(int, preperiod))
    repeating = tuple(map(int, period))
    return AA(continued_fraction((initial, repeating)).value())


def tail_endpoints(word, extension, forbidden_words):
    """Return the extended interval's two endpoints in the parent's tail coordinate.

    Find the lower and upper endpoint tails after word+extension, then
    apply the extension's continued-fraction map. Applying F_word to the
    returned pair gives the actual lower and upper endpoints, in that order.
    For word='12' and extension='1', the returned values are approximately
    (0.5584814274, 0.7905698397) in the default language.
    """
    endpoints = []
    for lower in (True, False):
        preperiod, period = extremal_tail_cycle(word + extension, forbidden_words, lower=lower)
        value = periodic_tail_value(preperiod, period)
        for digit in reversed(extension):
            value = 1 / (int(digit) + value)
        endpoints.append(value)
    return tuple(endpoints)


def state_r_bounds(state, word):
    """Return the state's exact rational interval for r = q_previous/q.

    Keep the last memory digits of word, or the whole matched forbidden
    prefix if it is longer. Apply the reversed suffix's continued-fraction
    map to z in [1/4, 4/5] to get the r interval. For suffix '12' this is
    r = (1+z)/(3+2*z), giving [5/14, 9/23].
    """
    from sage.all import QQ

    match_length, _, suffix = state
    retained = word[-max(len(suffix), match_length):]
    lower, upper = QQ((1, 4)), QQ((4, 5))
    for digit in map(int, retained):
        lower, upper = 1 / (digit + upper), 1 / (digit + lower)
    return lower, upper


def normalized_width_bounds(xi, omega, parity, r_bounds, anchor):
    """Enclose the full width divided by the derivative at anchor.

    The width is (-1)^parity * (omega-xi) * (1+r*anchor)^2 /
    ((1+r*xi)*(1+r*omega)). Its derivative has a linear numerator.
    Check its possible interior extremum as well as both ends of r.
    Example: xi=1/5, omega=4/5, anchor=9/20, r in [0,1] gives
    [7/12,3/5]; the minimum occurs at r=10/13, inside the interval.
    """
    points = list(r_bounds)
    slope = anchor * (xi + omega) - 2 * xi * omega
    if slope != 0:
        critical = (xi + omega - 2 * anchor) / slope
        if r_bounds[0] < critical < r_bounds[1]:
            points.append(critical)
    widths = [(-1)**parity * (omega - xi) * (1 + r * anchor)**2
              / ((1 + r * xi) * (1 + r * omega)) for r in points]
    return min(widths), max(widths)


def compute_state_data(state, word, extension_words, forbidden_words, *, r_bounds=None, anchor=None):
    """Return width, r bounds, parity, anchor ID, and the exact endpoint-to-ID dict.

    Defaults use state_r_bounds() and the tail giving the lower endpoint.
    Explicit r_bounds is a closed rational interval, including a single point;
    anchor is an exact real in [0,1]. Both affect normalization, not endpoints.
    Example: for word='33', pass r_bounds=('3/10','31/100') and
    anchor=periodic_tail_value('', '3') to use [0;overline(3)] as reference.
    Two calls with the same state key can therefore describe different boxes
    or derivative references. Return the chosen values as r_bounds and anchor.

    Visit legal extensions in ID order, taking the lower endpoint first.
    Assign each distinct exact tail value its first-appearance ID, before
    rounding. For [xi, omega, x2, omega], the IDs are [0, 1, 2, 1].
    With default settings, state (0, 0, '12') has 54 endpoints, anchor
    ID 0, and r bounds (5/14, 9/23). Extension '1' uses IDs (2, 1).
    """
    from sage.all import AA, QQ

    _, parity, _ = state
    r_bounds = state_r_bounds(state, word) if r_bounds is None else tuple(map(QQ, r_bounds))
    if len(r_bounds) != 2 or not 0 <= r_bounds[0] <= r_bounds[1] <= 1:
        raise ValueError(f'Invalid r interval for {word!r}: {r_bounds}')
    xi, omega = tail_endpoints(word, '', forbidden_words)
    anchor = xi if anchor is None else AA(anchor)
    if not 0 <= anchor <= 1:
        raise ValueError(f'Invalid derivative reference for {word!r}: {anchor}')

    endpoint_ids = {}
    for extension in dict.fromkeys(extension_words):
        if any(bad in word + extension for bad in forbidden_words):
            continue
        for endpoint in tail_endpoints(word, extension, forbidden_words):
            endpoint_ids.setdefault(endpoint, len(endpoint_ids))
    # Keep endpoint IDs unchanged; add a separate reference only when needed.
    # Example: a periodic reference may get ID 6 after six interval endpoints.
    anchor_id = endpoint_ids.setdefault(anchor, len(endpoint_ids))

    return {
        'width_bounds': normalized_width_bounds(xi, omega, parity, r_bounds, anchor),
        'parity': parity,
        'r_bounds': r_bounds,
        'anchor': anchor,
        'anchor_id': anchor_id,
        'endpoints': endpoint_ids,
    }


def read_anchor(record):
    """Read a rational or periodic reference; null selects the lower tail.

    Examples: '1/2' is rational, and {'preperiod': '', 'period': '3'}
    denotes [0;overline(3)]. The leading 0 is supplied by the evaluator.
    """
    from sage.all import QQ

    if record is None:
        return None
    if isinstance(record, str):
        return QQ(record)
    if isinstance(record, dict) and set(record) == {'preperiod', 'period'}:
        preperiod, period = record['preperiod'], record['period']
        if (isinstance(preperiod, str) and isinstance(period, str) and period
                and all(d in '1234' for d in preperiod + period)):
            return periodic_tail_value(preperiod, period)
    raise ValueError(f'Invalid derivative reference: {record!r}')


def read_state_spec(path):
    """Load the states/rows JSON, rejecting duplicate keys anywhere in it."""
    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f'Duplicate JSON key: {key!r}')
            result[key] = value
        return result

    with Path(path).open() as source:
        data = json.load(source, object_pairs_hook=unique_object)
    if not isinstance(data, dict) or not isinstance(data.get('states'), dict):
        raise ValueError('Expected a JSON object containing a states object')
    return data


def read_states(path, representatives, forbidden_words, *, state_options=None):
    """Return ordinary states followed by the JSON's named states, in ID order.

    Read the top-level 'states' section; read_rows handles the row intervals.
    Each name maps to {'word': '33', 'r': ['13/43','19/62'], 'anchor': ...}.
    With 22 ordinary states, two names for word '33' get IDs 22 and 23,
    even if their suffix keys agree. null means the lower-tail reference.
    All r endpoints must be exact strings or integers; point boxes are allowed.
    Each State holds exact r_bounds and anchor; anchor_record keeps the JSON input.
    """
    state_options = {} if state_options is None else state_options
    if state_options.keys() - representatives.keys():
        raise ValueError('State options contain an unknown state key')
    states = []

    def append(key, word, name=None, anchor_record=None, **options):
        data = compute_state_data(key, word, [''], forbidden_words, **options)
        states.append(State(len(states), name, key, word,
                            data['r_bounds'], data['anchor'], anchor_record))

    for key, word in sorted(representatives.items()):
        append(key, word, **state_options.get(key, {}))
    if path is None:
        return states

    data = read_state_spec(path)
    memory = len(next(iter(representatives))[2])
    for name, record in data['states'].items():
        if (not name.strip() or not isinstance(record, dict)
                or set(record) != {'word', 'r', 'anchor'}):
            raise ValueError(f'State {name!r} must specify word, r, and anchor')
        word, bounds = record['word'], record['r']
        if (not isinstance(word, str) or not word or any(d not in '1234' for d in word)
                or any(bad in word for bad in forbidden_words)):
            raise ValueError(f'Invalid word for state {name!r}: {word!r}')
        key = prefix_state_key(word, memory, forbidden_words)
        if key not in representatives:
            raise ValueError(f'State {name!r} has no corresponding ordinary suffix state')
        if (not isinstance(bounds, list) or len(bounds) != 2
                or any(type(x) not in (str, int) for x in bounds)):
            raise ValueError(f'State {name!r} needs two exact rational r endpoints')
        try:
            append(key, word, name, record['anchor'], r_bounds=bounds,
                   anchor=read_anchor(record['anchor']))
        except (ValueError, TypeError, ZeroDivisionError) as error:
            raise ValueError(f'Invalid parameters for state {name!r}: {error}') from error
    return states


def read_successors(records, names):
    """Read append pairs and optional destination choices from a row's JSON.

    Example: {'append': ['33','33'], 'states': ['periodic',None]} selects
    periodic on the left and the usual destination on the right. Keep choices
    here; register_successors resolves IDs and checks the actual transitions.
    {'ordinary': True} selects the ordinary state even for an empty word;
    None keeps the current state for an empty word.
    Each word uses digits 1-3; one may be empty, but not both.
    """
    if not isinstance(records, list):
        raise ValueError('Expected successors to be a list')
    successors = []
    for record in records:
        if (not isinstance(record, dict) or 'append' not in record
                or record.keys() - {'append', 'states'}):
            raise ValueError('Each successor must specify append and optionally states')
        words = record['append']
        if (not isinstance(words, list) or len(words) != 2
                or any(not isinstance(word, str) or any(d not in DIGITS for d in word) for word in words)
                or not any(words)):
            raise ValueError(f'Successor needs two words in digits 1-3, not both empty: {words!r}')
        move = {'append': list(words)}
        if 'states' in record:
            pair = record['states']
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f'Successor states must contain two destination choices: {pair!r}')
            for destination in pair:
                if destination is None or (isinstance(destination, str) and destination in names):
                    continue
                if (isinstance(destination, dict) and set(destination) == {'ordinary'}
                        and destination['ordinary'] is True):
                    continue
                raise ValueError(f'Successor destination must be a registered name, null, or '
                                 f'{{"ordinary": true}}: {destination!r}')
            move['states'] = list(pair)
        successors.append(move)
    return successors


def read_rows(path, states):
    """Return the optional rows with exact rational ratio and band endpoints.

    Each row names two registered states and supplies ratio and band pairs.
    Example input: {'states': ['periodic','lower'], 'ratio': ['3/4','5/4'],
    'band': ['21/128','23/128']}. Return the same three fields, converting
    each interval to a pair of Fractions. Preserve optional successor choices
    after validating their word pairs and destinations with read_successors.
    Ratios are positive; bands lie in [0,1] and use exact dyadic endpoints.
    """
    if path is None:
        return []
    records = read_state_spec(path).get('rows', [])
    if not isinstance(records, list):
        raise ValueError('Expected rows to be a list')
    names = {state.name for state in states if state.name is not None}
    rows = []
    for record in records:
        if not isinstance(record, dict) or not {'states', 'ratio', 'band'} <= record.keys():
            raise ValueError('Each row must specify states, ratio, and band')
        pair = record['states']
        if (not isinstance(pair, list) or len(pair) != 2
                or any(not isinstance(name, str) or name not in names for name in pair)):
            raise ValueError(f'Row must name two registered states: {pair!r}')
        row = {'states': list(pair)}
        for field in ('ratio', 'band'):
            interval = record[field]
            if (not isinstance(interval, list) or len(interval) != 2
                    or any(type(x) not in (str, int) for x in interval)):
                raise ValueError(f'Row {field} needs two exact rational endpoints')
            try:
                lower, upper = map(Fraction, interval)
            except (ValueError, ZeroDivisionError) as error:
                raise ValueError(f'Invalid row {field}: {interval!r}') from error
            if not lower < upper or (field == 'ratio' and lower <= 0):
                raise ValueError(f'Invalid row {field}: {interval!r}')
            if field == 'band' and (not 0 <= lower < upper <= 1
                    or any((DENOMINATOR * x).denominator != 1 for x in (lower, upper))):
                raise ValueError(f'Row band must lie in [0,1] with dyadic endpoints: {interval!r}')
            row[field] = (lower, upper)
        if 'successors' in record:
            row['successors'] = read_successors(record['successors'], names)
        rows.append(row)
    return rows


def derivative_scale_bounds(word, extension, r_bounds, forbidden_words, *,
                            parent_anchor=None, child_anchor=None):
    """Bound |F_(word+extension)'(eta)| / |F_word'(xi)| over the whole r interval.

    Xi and eta are the parent and child derivative references. Omitted values
    use their lower-endpoint tails; explicit values allow a change of reference.
    Use the usual continued-fraction matrix [[p_h, p_(h-1)], [q_h, q_(h-1)]].
    Thus a=p_h, b=p_(h-1), c=q_h, d=q_(h-1), and F_extension(t)=(a+b*t)/(c+d*t).
    For extension '12', (a, b, c, d)=(2, 1, 3, 1).
    Composition gives the scale ((1+r*xi) / ((d+r*b)*eta+c+r*a))**2.
    Its positive ratio is monotone in r, so the interval endpoints give
    exact extrema.

    For default state 0 and extension '1', the scale ranges from about
    0.255688 to 0.259591. Following the minimizing tail exactly preserves
    the lower endpoint and gives a constant scale, such as xi**2 for '3'.
    With parent_anchor=child_anchor=[0;overline(3)], extension '33' instead
    has constant scale anchor**4 over every r interval.
    """
    # Start with (p_0, p_(-1), q_0, q_(-1)) for the empty extension.
    a, b, c, d = 0, 1, 1, 0
    for digit in map(int, extension):
        a, b, c, d = digit * a + b, a, digit * c + d, c
    xi = tail_endpoints(word, '', forbidden_words)[0] if parent_anchor is None else parent_anchor
    eta = tail_endpoints(word + extension, '', forbidden_words)[0] if child_anchor is None else child_anchor
    scales = [((1 + r * xi) / ((d + r * b) * eta + c + r * a))**2
              for r in r_bounds]
    return min(scales), max(scales)


def write_state_data(output, representatives, extension_words, forbidden_words, lower_tail_depth,
                     *, state_options=None, states=None, extension_targets=None, extension_sources=None):
    """Compute and write each state's numeric data, in state-ID order.

    Take one representative word, compute its data, then write its block.
    states is the ID-ordered list from read_states(); omitted means ordinary states.
    Named states retain separate IDs even when they share an ordinary suffix key.
    state_options supplies optional r_bounds and anchor by state key. For example,
    {key: {'anchor': periodic_tail_value('', '3')}} changes that state's reference.
    extension_targets comes from expand_transition_candidates(): None selects
    the default destination, while an integer selects that exact state ID.
    A mismatched suffix or an r image outside the destination writes -1.
    The first line stores the width's lower and upper numerators.
    The second line stores parity, lower and upper r numerators, anchor
    ID, and endpoint count. Bounds are rounded outward over DENOMINATOR.
    Then write one lower/upper numerator pair per distinct endpoint.
    The endpoint ID is its zero-based row number within this list.
    IDs follow first appearance in the candidate words. For example,
    the empty extension uses IDs (0, 1), and extension '1' uses (2, 1)
    in the first state. The shared upper endpoint appears once in the list.

    Finish with one row per candidate ID, including repeated extension words.
    An unusable candidate writes '-1'. A legal row contains seven integers

        child_id tail_flag constant_tag scale_lower scale_upper endpoint0 endpoint1

    Tail flag 1 requires a nonempty extension of at most lower_tail_depth
    digits, matching the minimizing tail through its next-to-last digit.
    Equal positive constant tags certify exactly equal, r-independent scales
    across all parent states. Scale bounds are numerators over DENOMINATOR, and
    the two endpoint IDs refer to this parent's endpoint list.
    With --length 1 and --lower-tail-depth 0 in the default language,
    state 0 has six endpoints and four extensions. Its complete block is

        124905066861958 126493390753360
        0 100526777396662 110142382191127 0 6
        74290155475950 74290155475951
        222525627220369 222525627220370
        157198546780128 157198546780129
        100866487089948 100866487089949
        124330156573740 124330156573741
        86238011931456 86238011931457
        0 0 1 281474976710656 281474976710656 0 1
        11 0 0 71969748764786 73068384612800 2 1
        4 0 0 33841015631187 34016662693599 3 4
        12 0 2 19607523429388 19607523429389 0 5

    Lines 1 and 2 are width and state information. Lines 3 through 8 are
    endpoints 0 through 5. Lines 9 through 12 are transitions for '', '1',
    '2', and '3'. All tail flags are 0 because the configured depth is 0.
    The next state's width line follows immediately after this block.
    """
    if states is None:
        states = read_states(None, representatives, forbidden_words, state_options=state_options)
    elif state_options:
        raise ValueError('Pass resolved states or state_options, not both')
    if extension_targets is None:
        extension_targets = [None] * len(extension_words)
    if (len(extension_targets) != len(extension_words)
            or any(target is not None and (type(target) is not int or not 0 <= target < len(states))
                   for target in extension_targets)):
        raise ValueError('Expected one valid destination ID or None per candidate')
    ordinary_ids = {state.key: state.id for state in states if state.name is None}

    def enabled(parent, slot):
        # Slot zero supplies parent endpoints even for named states.
        # In local mode only ordinary states may use the other default slots.
        if extension_sources is None or slot == 0:
            return True
        source = extension_sources[slot]
        return parent.name is None if source is None else source == parent.id

    state_data = [
        compute_state_data(state.key, state.word,
                           [w for i, w in enumerate(extension_words) if enabled(state, i)],
                           forbidden_words, r_bounds=state.r_bounds, anchor=state.anchor)
        for state in states]
    constant_scale_ids = {}
    for parent in states:
        state_key, word = parent.key, parent.word
        parent_data = state_data[parent.id]
        lower, upper = parent_data['width_bounds']
        width_lower = (DENOMINATOR * lower).floor()
        width_upper = (DENOMINATOR * upper).ceil()
        # 1. Append the normalized-width bounds in the chosen dyadic unit.
        # State 0 in the small example above writes
        #   124905066861958 126493390753360
        output.write(f'{width_lower} {width_upper}\n')

        r_lower, r_upper = parent_data['r_bounds']
        state_header = (
            parent_data['parity'],
            (DENOMINATOR * r_lower).floor(),
            (DENOMINATOR * r_upper).ceil(),
            parent_data['anchor_id'],
            len(parent_data['endpoints']),
        )
        # 2. Append parity, r lower/upper numerators, anchor ID, and endpoint count.
        # State 0 in the small example writes
        #   0 100526777396662 110142382191127 0 6
        output.write(' '.join(map(str, state_header)) + '\n')

        # 3. Append one lower/upper numerator pair per endpoint, in ID order.
        # State 0 in the small example writes all six endpoint rows below.
        #   74290155475950 74290155475951
        #   222525627220369 222525627220370
        #   157198546780128 157198546780129
        #   100866487089948 100866487089949
        #   124330156573740 124330156573741
        #   86238011931456 86238011931457
        for endpoint in parent_data['endpoints']:
            lower = (DENOMINATOR * endpoint).floor()
            upper = (DENOMINATOR * endpoint).ceil()
            output.write(f'{lower} {upper}\n')

        # 4. Append one transition row per candidate, including the empty word.
        # State 0 in the small example writes all four rows for '', '1', '2', '3'.
        #   0 0 1 281474976710656 281474976710656 0 1
        #   11 0 0 71969748764786 73068384612800 2 1
        #   4 0 0 33841015631187 34016662693599 3 4
        #   12 0 2 19607523429388 19607523429389 0 5
        minimizing_tail = lower_tail_prefix(word, lower_tail_depth, forbidden_words)
        for slot, (extension, target) in enumerate(zip(extension_words, extension_targets)):
            extended_word = word + extension
            # Default state 0 rejects '313231313', which contains '31313'.
            if not enabled(parent, slot) or any(bad in extended_word for bad in forbidden_words):
                output.write('-1\n')
                continue

            # Appending '1' to state (0, 0, '12') gives (1, 1, '21'), ID 11.
            memory = len(state_key[2])
            child_key = prefix_state_key(extended_word, memory, forbidden_words)
            # Original IDs use the ordinary destination (or self for '').
            # Extra IDs select a registered state, e.g. '33' -> periodic ID 22.
            if target is None:
                child_id = parent.id if not extension else ordinary_ids[child_key]
            else:
                child_id = target
            if states[child_id].key != child_key:
                output.write('-1\n')
                continue
            child_data = state_data[child_id]

            # Require the whole r image, not just an intersection, to fit.
            # An image [23/32,14/19] cannot enter a box [0.72,0.73].
            image_lower, image_upper = extension_r_bounds(parent_data['r_bounds'], extension)
            child_lower, child_upper = child_data['r_bounds']
            if not child_lower <= image_lower <= image_upper <= child_upper:
                output.write('-1\n')
                continue

            # Evaluate the derivative scale at both r endpoints. A constant
            # gets one global tag, reused wherever the exact same value occurs.
            # The empty extension has scale 1, receives tag 1, and reuses it.
            # Default state 0 with extension '3' has scale xi**2 and gets tag 2.
            # Periodic state 22 returning via '33' instead has scale anchor**4;
            # targeting lower state 23 uses its lower-tail reference instead.
            scale_lower, scale_upper = derivative_scale_bounds(
                word, extension, parent_data['r_bounds'], forbidden_words,
                parent_anchor=parent_data['anchor'], child_anchor=child_data['anchor'])
            constant_tag = 0
            if scale_lower == scale_upper:
                constant_tag = constant_scale_ids.setdefault(scale_lower, len(constant_scale_ids) + 1)

            # For tail '31312...', '312' matches through its next-to-last digit.
            # Empty extensions and words beyond the configured depth get flag 0.
            follows_tail = (bool(extension) and len(extension) <= lower_tail_depth
                            and extension[:-1] == minimizing_tail[:len(extension) - 1])

            # Look up the child ends in the parent's exact endpoint dictionary.
            # Extension '1' from default state 0 reuses endpoint IDs (2, 1).
            endpoint0, endpoint1 = (parent_data['endpoints'][value]
                                   for value in tail_endpoints(word, extension, forbidden_words))
            record = (
                child_id, int(follows_tail), constant_tag,
                (DENOMINATOR * scale_lower).floor(),
                (DENOMINATOR * scale_upper).ceil(),
                endpoint0, endpoint1,
            )
            output.write(' '.join(map(str, record)) + '\n')


def write_metadata(output, args, representatives, extension_words, extension_pairs, forbidden_words,
                   *, states=None, extension_targets=None, extension_sources=None,
                   rows=(), ratio_cuts=None, bands=None):
    """Write JSON settings and labels in the same ID order as the V2 numeric input.

    Store words as digit arrays, including [] for the empty extension.
    Store rational values as exact fraction strings. With default settings,
    keys[0] is [0, 0, [1, 2]], prototypes[0] is [1, 2], and the first four
    extensions are [[], [1], [2], [3]]. Pair [0, 1, 0] appends '1' on the
    right. The first two bands are ['0', '1'] and ['0', '1/16'].

    Radicand identifies the quadratic field containing the extremal tails.
    Prehistory interval is the z range used to compute each state's r bounds.
    """
    state_keys = sorted(representatives) if states is None else [state.key for state in states]
    prototypes = ([representatives[key] for key in state_keys] if states is None
                  else [state.word for state in states])
    if ratio_cuts is None or bands is None:
        ratio_cuts, bands = build_grids(args, rows)
    metadata = {
        # Generation settings. Base is normalized, so '1.02' becomes '51/50'.
        'format': format_tag(DENOMINATOR.bit_length() - 1),
        'language': args.forbidden,
        'forbidden': [list(map(int, word)) for word in forbidden_words],
        'memory': args.memory,
        'length': args.length,
        'lower_tail_depth': args.lower_tail_depth,
        'macro': args.macro,
        'grid': args.grid,
        'base': str(args.base),
        'low': args.low,
        'high': args.low + len(ratio_cuts) - 2,
        # Labels indexed by state ID, extension ID, pair ID, and interval type.
        'keys': [[matched, parity, list(map(int, suffix))]
                 for matched, parity, suffix in state_keys],
        'prototypes': [list(map(int, word)) for word in prototypes],
        'extensions': [list(map(int, word)) for word in extension_words],
        'pairs': extension_pairs,
        'bands': [[str(lower), str(upper)] for lower, upper in bands],
        # Exact-arithmetic conventions used for state data.
        'radicand': {'313': 5, '31313': 462, '31313,13131': 41667}[args.forbidden],
        'prehistory_interval': ['1/4', '4/5'],
    }
    named_states = [state for state in (states or []) if state.name is not None]
    if named_states:
        metadata['named_state_ids'] = {state.name: state.id for state in named_states}
        # Keep exact input data, so regeneration needs no original JSON path.
        metadata['additional_states'] = {
            state.name: {'word': state.word, 'r': list(map(str, state.r_bounds)),
                         'anchor': state.anchor_record} for state in named_states}
        # Parallel to extensions: null is the default, an ID fixes the target.
        # Repeated '33' entries can therefore select IDs 22 and 23 separately.
        metadata['extension_targets'] = ([None] * len(extension_words) if extension_targets is None
                                         else extension_targets)
    if rows:
        # Bin labels now index the explicit cuts; save seed exponents separately.
        # Example: seed [-1,0] plus cuts 3/4,5/4 has four labels -1,0,1,2.
        metadata['base_exponents'] = [args.low, args.high]
        metadata['ratio_cuts'] = list(map(str, ratio_cuts))
        metadata['additional_rows'] = []
        for row in rows:
            record = {'states': row['states'], 'ratio': list(map(str, row['ratio'])),
                      'band': list(map(str, row['band']))}
            if 'successors' in row:
                # Keep append words and optional names so regeneration restores IDs.
                # Example: ['31','321'] must remain registered after the JSON is gone.
                record['successors'] = row['successors']
            metadata['additional_rows'].append(record)
    if extension_sources is not None:
        metadata['extension_sources'] = extension_sources
    if DENOMINATOR != 1 << 48:
        # Record only non-default precision; old metadata stays byte-for-byte equal.
        # dyadic_bits=56 means each bound numerator is divided by 2^56.
        metadata['dyadic_bits'] = DENOMINATOR.bit_length() - 1
    json.dump(metadata, output, indent=2)
    output.write('\n')


if __name__ == '__main__':
    # From the repository root, run with a fresh output path.
    #   sage -python -B prepare.py --output /tmp/demo --grid 4 \
    #       --length 1 --lower-tail-depth 0 --base 3/2 --low -1 --high 0
    args = parse_args()
    # Choose one denominator for every numeric section in this run.
    # Example: --bits 56 writes exactly 1 as 72057594037927936 twice.
    DENOMINATOR = 1 << args.bits
    forbidden_words = tuple(args.forbidden.split(','))
    representatives = representative_prefixes(args.memory, forbidden_words)
    states = read_states(args.states, representatives, forbidden_words)
    rows = read_rows(args.states, states)
    ratio_cuts, bands = build_grids(args, rows)
    extension_words, extension_pairs = candidate_extensions(args, representatives, forbidden_words)
    extension_sources = None
    if args.local_successors:
        extension_targets = [None] * len(extension_words)
        extension_sources = [None] * len(extension_words)
    else:
        extension_words, extension_pairs, extension_targets = expand_transition_candidates(
            states, extension_words, extension_pairs, forbidden_words)
    extension_words, extension_pairs, extension_targets = register_successors(
        states, extension_words, extension_pairs, extension_targets, rows, forbidden_words,
        sources=extension_sources)
    path = args.output.expanduser().with_suffix('.dat')
    meta_path = path.with_suffix('.meta.json')
    path.parent.mkdir(parents=True, exist_ok=True)
    with StringIO() as output, StringIO() as meta_output:
        # One line with the format tag, counts, and ratio-bin limits.
        #   FREIMAN_DYADIC_GRAPH_V2 26 4 -1 0 4 6
        write_header(output, args, state_count=len(states),
                     extension_count=len(extension_words), pair_count=len(extension_pairs),
                     bin_count=len(ratio_cuts) - 1, type_count=len(bands))

        # Write grid lines of scaled endpoints, starting with [0, 1].
        # The four lines below are the complete output of this step for --grid 4.
        #   0 281474976710656
        #   0 140737488355328
        #   70368744177664 211106232532992
        #   140737488355328 281474976710656
        # Row bands follow the original types; [21/128,23/128] gets a new ID.
        write_relative_intervals(output, bands)

        # Write one left ID, right ID, and flag per line. The example has six pairs.
        #   0 1 0
        #   0 2 0
        #   0 3 0
        #   1 0 0
        #   2 0 0
        #   3 0 0
        write_extension_pairs(output, extension_pairs)

        # Write the two enclosing numerators for each cut. The example has
        # three cuts at 2/3, 1, and 3/2, in that order.
        #   187649984473770 187649984473771
        #   281474976710656 281474976710656
        #   422212465065984 422212465065984
        # Insert row ratio endpoints in sorted order, e.g. 3/4 between 2/3 and 1.
        write_ratio_cuts(output, ratio_cuts)

        # Write each state's width, information, endpoints, and transitions.
        # With the example's four extension words, state (0, 0, '12') begins with
        #   124905066861958 126493390753360
        #   0 100526777396662 110142382191127 0 6
        # followed by six endpoint rows and four transition rows.
        write_state_data(output, representatives, extension_words, forbidden_words,
                         args.lower_tail_depth, states=states, extension_targets=extension_targets,
                         extension_sources=extension_sources)

        # Write matching settings and ID labels to the JSON buffer.
        # In the example, extensions is [[], [1], [2], [3]], and
        # lower_tail_depth is 0. A decimal base such as '1.5' becomes '3/2'.
        write_metadata(meta_output, args, representatives, extension_words, extension_pairs,
                       forbidden_words, states=states, extension_targets=extension_targets,
                       extension_sources=extension_sources, rows=rows, ratio_cuts=ratio_cuts, bands=bands)

        # Create both files after all calculations. If either save fails,
        # remove files created in this attempt. Exclusive mode protects existing files.
        with ExitStack() as rollback:
            with path.open('x', encoding='ascii') as destination:
                rollback.callback(path.unlink)
                with meta_path.open('x', encoding='ascii') as meta_destination:
                    rollback.callback(meta_path.unlink)
                    destination.write(output.getvalue())
                    meta_destination.write(meta_output.getvalue())
            rollback.pop_all()
