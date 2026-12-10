"""Encode a fixed anchored table for the unmodified V2 coverage kernel."""

import argparse
from bisect import bisect_right
from contextlib import ExitStack
from dataclasses import dataclass
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys

from sage.all import AA, QQ

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from prepare import (DENOMINATOR, periodic_tail_value, prefix_state_key,
                     state_r_bounds, tail_endpoints)

FORMAT = 'FREIMAN_DYADIC_GRAPH_V2'


@dataclass(frozen=True)
class State:
    word: str
    key: tuple
    r_bounds: tuple
    anchor: object


def bounds(values):
    lo, hi = values
    return f'{AA(DENOMINATOR * lo).floor()} {AA(DENOMINATOR * hi).ceil()}'


def exact_interval(record):
    lo, hi = map(QQ, record)
    if lo >= hi or any((x * DENOMINATOR).denominator() != 1 for x in (lo, hi)):
        raise ValueError(f'Expected an increasing dyadic interval at V2 precision: {record}')
    return lo, hi


def reference(record, lower_tail):
    if record is None:
        return lower_tail
    if isinstance(record, str):
        return QQ(record)
    preperiod, period = record['preperiod'], record['period']
    if not period or any(d not in '1234' for d in preperiod + period):
        raise ValueError(f'Invalid continued-fraction reference: {record}')
    return periodic_tail_value(preperiod, period)


def derivative_scale(extension, parent, child):
    # F_extension(t) = (a*t+b)/(c*t+d).
    a, b, c, d = 1, 0, 0, 1
    for digit in map(int, extension):
        a, b, c, d = b, a + digit * b, d, c + digit * d
    x, y = parent.anchor, child.anchor
    # The positive fractional-linear ratio is monotone on the r interval.
    scales = [((1 + r * x) / ((c + r * a) * y + d + r * b)) ** 2
              for r in parent.r_bounds]
    return min(scales), max(scales)


def read_base(source):
    meta = json.loads(source.with_suffix('.meta.json').read_text())
    lines = source.with_suffix('.dat').read_text().splitlines()
    tag, *counts = lines[0].split()
    states, extensions, low, high, types, pairs = map(int, counts)
    bins = high - low + 1
    if (tag != FORMAT or meta['format'] != FORMAT
            or (states, extensions, low, high, types, pairs) != (
                len(meta['keys']), len(meta['extensions']), meta['low'], meta['high'],
                len(meta['bands']), len(meta['pairs']))):
        raise ValueError('Base metadata does not match its V2 header')
    pair_records = lines[1 + types:1 + types + pairs]
    cursor = 1 + types + pairs + bins + 1
    blocks = []
    for _ in range(states):
        endpoints = int(lines[cursor + 1].split()[-1])
        next_state = cursor + 2 + endpoints + extensions
        blocks.append(lines[cursor:next_state])
        cursor = next_state
    bits = source.with_suffix('.alive.bin').read_bytes()
    if (cursor != len(lines) or len(bits) != states * states * bins * types
            or bits.translate(None, b'\x00\x01')):
        raise ValueError('Invalid base V2 data size or adoption bytes')
    cuts = [QQ(meta['base']) ** k for k in range(low, high + 2)]
    return meta, pair_records, blocks, cuts, bits


def encode(spec, base_source):
    base, pairs, base_blocks, base_cuts, base_alive = read_base(base_source)
    forbidden = tuple(base['language'].split(','))
    memory = base['memory']

    def key(word):
        return prefix_state_key(word, memory, forbidden)

    @cache
    def endpoints(word, extension=''):
        return tail_endpoints(word, extension, forbidden)

    states = []
    base_ids = {}
    for prototype in base['prototypes']:
        word = ''.join(map(str, prototype))
        word_key = key(word)
        base_ids[word_key] = len(states)
        states.append(State(word, word_key, state_r_bounds(word_key, word), endpoints(word)[0]))
    base_count = len(states)
    names = {}
    for name, record in spec['states'].items():
        word = record['word']
        word_key = key(word)
        if (word_key not in base_ids or any(d not in '1234' for d in word)
                or any(bad in word for bad in forbidden)):
            raise ValueError(f'Invalid prototype for {name}: {word!r}')
        lo, hi = map(QQ, record['r'])
        base_lo, base_hi = states[base_ids[word_key]].r_bounds
        anchor = reference(record['anchor'], endpoints(word)[0])
        if not (base_lo <= lo <= hi <= base_hi and 0 <= anchor <= 1):
            raise ValueError(f'Invalid r box or reference for {name}')
        names[name] = len(states)
        states.append(State(word, word_key, (lo, hi), anchor))

    extensions = [{'word': ''.join(map(str, w))} for w in base['extensions']]
    slots = {}
    extra_pairs = {}
    bands = [tuple(map(QQ, band)) for band in base['bands']]
    extra_rows = []
    cuts = set(base_cuts)
    for row in spec['rows']:
        left, right = (names[name] for name in row['states'])
        ratio = exact_interval(row['ratio'])
        band = exact_interval(row['band'])
        if not (base_cuts[0] <= ratio[0] < ratio[1] <= base_cuts[-1]
                and 0 <= band[0] < band[1] <= 1):
            raise ValueError(f'Row outside the base ratio range or [0,1]: {row["states"]}')
        cuts.update(ratio)
        if band not in bands:
            bands.append(band)
        extra_rows.append((left, right, ratio, bands.index(band)))
        for move in row['successors']:
            words = move['append']
            if not any(words):
                raise ValueError('A successor must append digits on at least one side')
            pair = []
            for source, extension, name in zip(
                    (left, right), words, move.get('states', [None, None]), strict=True):
                parent = states[source]
                word = parent.word + extension
                if any(d not in '123' for d in extension) or any(bad in word for bad in forbidden):
                    raise ValueError(f'Illegal extension {parent.word}+{extension}')
                child = base_ids[key(word)] if name is None else names[name]
                if states[child].key != key(word):
                    raise ValueError(f'Wrong target state for {parent.word}+{extension}')
                if not extension and source == child:
                    pair.append(0)
                    continue
                edge = (source, extension, child)
                if edge not in slots:
                    slots[edge] = len(extensions)
                    extensions.append({'word': extension, 'from_state_id': source, 'to_state_id': child})
                pair.append(slots[edge])
            extra_pairs[tuple(pair)] = None
    if not extra_rows:
        raise ValueError('The fixed table has no added rows')

    last_base_tag = max(int(line.split()[2]) for block in base_blocks
                        for line in block[-len(base['extensions']):] if line != '-1')
    tags = {}
    local_values = [{} for _ in states]
    records = [{} for _ in states]

    def write_transition(source, extension, target, slot):
        parent, child = states[source], states[target]
        lo, hi = parent.r_bounds
        for digit in map(int, extension):
            lo, hi = 1 / (digit + hi), 1 / (digit + lo)
        if not child.r_bounds[0] <= lo <= hi <= child.r_bounds[1]:
            raise ValueError(f'r image does not fit target for state {source} + {extension!r} -> {target}')
        scale = derivative_scale(extension, parent, child)
        tag = tags.setdefault(scale[0], last_base_tag + len(tags) + 1) if scale[0] == scale[1] else 0
        values = local_values[source]
        first, last = (values.setdefault(t, len(values)) for t in endpoints(parent.word, extension))
        records[source][slot] = f'{target} 0 {tag} {bounds(scale)} {first} {last}'

    for source in range(base_count, len(states)):
        write_transition(source, '', source, 0)
    for (source, word, target), slot in slots.items():
        write_transition(source, word, target, slot)

    new_blocks = []
    for i, state in enumerate(states[base_count:], start=base_count):
        x, y = endpoints(state.word)
        # Each normalization factor is positive and monotone in r.
        factors = [[(1 + r * state.anchor) / (1 + r * t) for r in state.r_bounds]
                   for t in (x, y)]
        span = (-1) ** state.key[1] * (y - x)
        width = (span * min(factors[0]) * min(factors[1]),
                 span * max(factors[0]) * max(factors[1]))
        values = local_values[i]
        anchor_id = values.setdefault(state.anchor, len(values))
        new_blocks.append([bounds(width),
                           f'{state.key[1]} {bounds(state.r_bounds)} {anchor_id} {len(values)}',
                           *(bounds((t, t)) for t in values),
                           *(records[i].get(j, '-1') for j in range(len(extensions)))])

    cuts = sorted(cuts)
    bins, types, total = len(cuts) - 1, len(bands), len(states)
    base_bins, base_types = len(base_cuts) - 1, len(base['bands'])
    alive = bytearray(total * total * bins * types)

    def offset(left, right, k):
        return ((left * total + right) * bins + k) * types

    old_bins = [bisect_right(base_cuts, cut) - 1 for cut in cuts[:-1]]
    for left, right in product(range(base_count), repeat=2):
        for k, old in enumerate(old_bins):
            source = ((left * base_count + right) * base_bins + old) * base_types
            target = offset(left, right, k)
            alive[target:target + base_types] = base_alive[source:source + base_types]
    for left, right, (lo, hi), band in extra_rows:
        for k in range(cuts.index(lo), cuts.index(hi)):
            alive[offset(left, right, k) + band] = 1

    pairs += [f'{left} {right} 0' for left, right in extra_pairs]
    for block in base_blocks:
        block.extend(['-1'] * (len(extensions) - len(base['extensions'])))
    low = base['low']
    header = f'{FORMAT} {total} {len(extensions)} {low} {low + bins - 1} {types} {len(pairs)}'
    metadata = {
        'format': FORMAT,
        'language': base['language'],
        'memory': memory,
        'low': low,
        'high': low + bins - 1,
        'ratio_cuts': list(map(str, cuts)),
        'bands': [list(map(str, band)) for band in bands],
        'states': [{'id': i, 'word': s.word, 'key': s.key, 'r': list(map(str, s.r_bounds))}
                   for i, s in enumerate(states)],
        'anchors': [None] * base_count + [record['anchor'] for record in spec['states'].values()],
        'named_state_ids': names,
        'extensions': extensions,
        'added_rows': [{'states': [a, b], 'ratio': list(map(str, ratio)), 'band_id': i}
                       for a, b, ratio, i in extra_rows],
    }
    data = [header, *(bounds(band) for band in bands), *pairs, *(bounds((c, c)) for c in cuts)]
    for block in base_blocks + new_blocks:
        data.extend(block)
    return '\n'.join(data) + '\n', metadata, alive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('spec', type=Path, help='Fixed JSON states, rows and successor choices')
    parser.add_argument('output', type=Path, help='Output prefix for .dat, .meta.json and .alive.bin')
    parser.add_argument('--base', type=Path, default=HERE.parent / 'certificates' / 'original',
                        help='Prefix of the saved ordinary V2 table')
    args = parser.parse_args()
    data, metadata, alive = encode(json.loads(args.spec.read_text()), args.base)
    with ExitStack() as rollback:
        for suffix, content in (('.dat', data.encode()),
                                ('.meta.json', (json.dumps(metadata, indent=2) + '\n').encode()),
                                ('.alive.bin', alive)):
            path = args.output.with_suffix(suffix)
            with path.open('xb') as stream:
                rollback.callback(path.unlink)
                stream.write(content)
        rollback.pop_all()


if __name__ == '__main__':
    main()
