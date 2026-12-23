"""Propose exact row witnesses and cross-check the two printed appendices.

The accompanying Lean predicates test all endpoints, prefix relations,
adoptions, covers and noncentral inequalities on the resulting data.
"""
import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import re

from paper_labels import WORK, Quad, cf, digits, extrema, metadata, rat, rational, state
from paper_tables import CERTS, HERE, TABLES, require

PAPER = HERE.parent / 'doc/intervals.tex'
FREIMAN = Quad(462, Q(2221564096, 491993569), Q(283748, 491993569))
PRINTED_IDS = {
    'endpoint': [i for i in range(1, 61) if i not in (13, 19, 21, 22, 24, 25)],
    'original': list(range(1, 15)),
    'table': list(range(1, 11)),
}


def word(s):
    return tuple(map(int, s))


def parse_appendices(source):
    result = {'endpoint': {}, 'original': {}, 'table': {}}
    for table, size in [('hall-ray', 54), ('below-ray', 24)]:
        label = r'\label{tab:' + table + '}'
        require(source.count(label) == 1, f'{table}: expected exactly one table label')
        caption, end, _ = source.split(label, 1)[1].partition(r'\bottomrule')
        require(end, f'{table}: missing end of table')
        records = [s.strip() for s in caption.splitlines() if re.match(r'^\s*\d+\s*&', s)]
        require(len(records) == size, f'{table}: expected {size} printed rows')
        for number, line in enumerate(records, 1):
            j, ident, a, b, c, p, q, lo, hi = [v.strip() for v in line.rstrip('\\').split('&')]
            require(int(j) == number, f'{table}: unexpected table ordering')
            name = 'endpoint' if table == 'hall-ray' else ('original' if number <= 14 else 'table')
            d = 41667 if name == 'table' else 462
            lower = FREIMAN if lo == r'$c_{\mathrm F}$' else rational(d, lo)
            entries = result[name]
            require(int(ident) not in entries, 'repeated appendix ID')
            entries[int(ident)] = ((a, b, int(c), Q(int(p), 32), Q(int(q), 32)), lower, rational(d, hi))
    for name, entries in result.items():
        require(list(entries) == PRINTED_IDS[name], f'{name}: unexpected appendix IDs or order')
    return result


def appendices():
    return parse_appendices(PAPER.read_text())


@lru_cache(maxsize=None)
def ends(d, w):
    return tuple(cf(w, t) for t in extrema(d, state(d, w), len(w) % 2))


def interval(d, a, b, n, band):
    x, y = ends(d, a)
    u, v = ends(d, b)
    lo = x + u + n
    width = (y + v + n) - lo
    return tuple(lo + width * Q(p) for p in band)


def is_parent(a, b):
    return b.startswith(a) and set(b[len(a):]) <= set('123')


def ancestor(r, candidates):
    return next((a, b) for a, b, c in candidates if c == r['center'] and
                is_parent(a, r['a']) and is_parent(b, r['b']))


@lru_cache(maxsize=None)
def threshold(d, a, b, n):
    background = Quad(d, Q(0), Q(4, 19 if d == 462 else 181))
    bound = background
    for near, other in [(a, b), (b, a)]:
        s = state(d, near)
        t = state(d, other)

        def inward(prefix):
            return [cf(prefix[::-1] + (n,) + other, x) for x in extrema(d, t, 0)]

        for k, digit in enumerate(near):
            inward_max = max(inward(near[:k]))
            outward_max = max(cf(near[k+1:], x) for x in extrema(d, s, 0))
            bound = max(bound, digit + inward_max + outward_max)
        lower, upper = sorted(inward(near))
        for w in product((1, 2, 3), repeat=4):
            sequence = ''.join(map(str, near + w))
            if '31313' in sequence or (d == 41667 and '13131' in sequence):
                continue
            lo, hi = extrema(d, state(d, w[::-1]), 0)
            bound = max(bound, background + (lo - lower), background + (upper - hi))
    return bound


def overlaps(intervals):
    return all(a <= d and c <= b for (a, b), (c, d) in zip(intervals, intervals[1:]))


def entry(meta, r, n):
    a, b = word(r['a']), word(r['b'])
    p, q = map(Q, r['band'])
    lo, hi = interval(meta['radicand'], a, b, n, (p, q))
    fields = (*digits(a), *digits(b), rat(p), rat(q), lo.text(), hi.text())
    return (lo, hi), fields


def direct(meta, r, n):
    (lo, hi), fields = entry(meta, r, n)
    require(r.get('center', n) == n, 'entrance changed the center digit')
    a, b = word(r['a']), word(r['b'])
    i, j = divmod(r['state_pair_id'], len(meta['keys']))
    roots = []
    for t in r['types']:
        l, h = interval(meta['radicand'], a, b, n, meta['bands'][t])
        roots.append(((l, h), (i, j, r['bin'] - meta['low'], t, l.text(), h.text())))
    chain = [x for x, _ in roots]
    require(overlaps(chain) and chain[0][0] <= lo and hi <= chain[-1][1], 'uncovered direct band')
    return (lo, hi), [fields, (len(roots),)] + [f for _, f in roots]


def children(meta, r, group):
    n = r['center']
    if 'entrance' not in r:
        return [direct(meta, r, n)]
    e = group['entrances'][r['entrance']]
    require(all(r[k] == e[k] for k in ('a', 'b', 'band')), 'wrong parent')
    result = []
    for child in e['children']:
        require(any(child['append']) and
                all(r[k] + v == child[k] and set(v) <= set('123')
                    for k, v in zip(('a', 'b'), child['append'])), 'invalid append')
        result.append(direct(meta, child, n))
    return result


def propose(name, printed, work=WORK):
    source = 'ray' if name == 'endpoint' else 'roots'
    group = json.loads((CERTS / f'{source}.json').read_text())[name]
    rows = group['rows']
    require(len(rows) == {'endpoint': 85, 'original': 14, 'table': 10}[name], 'wrong row count')
    meta = metadata(name)
    d = meta['radicand']
    candidates = sorted({(r['a'], r['b'], r['center']) for r in rows},
                        key=lambda t: (len(t[0]) + len(t[1]), t))
    records, bounds = [], {}
    for ident, r in enumerate(rows, 1):
        n = r['center']
        (l, h), fields = entry(meta, r, n)
        a, b = map(word, ancestor(r, candidates))
        theta = threshold(d, a, b, n)
        lo, hi = max(l, theta), h
        if ident in printed:
            expected, x, y = printed[ident]
            require(expected == (r['a'], r['b'], n, *map(Q, r['band'])),
                    f'{name} ID {ident}: JSON differs from the appendix')
            require(lo <= x < y <= hi, f'{name} ID {ident}: printed interval is outside the exact one')
            lo, hi = x, y
        require(lo < hi, f'{name} ID {ident}: empty interval')
        bounds[ident] = (lo, hi)
        parts = children(meta, r, group)
        sub = [x for x, _ in parts]
        require(overlaps(sub) and sub[0][0] <= l and h <= sub[-1][1],
                f'{name} ID {ident}: child order is not a covering chain')
        core = (*digits(a), *digits(b), n, state(d, a), state(d, b), lo.text(), hi.text())
        records.append([(ident,), fields, core, (len(parts),)] + [v for _, part in parts for v in part])
    work.mkdir(exist_ok=True, parents=True)
    path = work / f'{name}.rows'
    with path.open('w') as f:
        print('ROWS_V2', d, len(records), file=f)
        for record in records:
            for fields in record:
                print(*fields, file=f)
    return path, bounds


if __name__ == '__main__':
    tables = appendices()
    for table in TABLES:
        path, xs = propose(table, tables[table])
        print(path, len(xs), 'rows')
        print('non-overlap after IDs', [i for i in range(1, len(xs)) if not overlaps([xs[i], xs[i+1]])])
