"""Propose exact V2 labels using only the standard library.

No Python number or index is trusted by the Lean theorem. In particular,
all active endpoint and derivative labels are checked against the actual
continued-fraction maps by ClosedTable.Check.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import json

from paper_tables import CERTS, HERE, TABLES, require

WORK = HERE / 'generated/paper'


def rat(x):
    return f'{x.numerator} {x.denominator}'


def digits(w):
    return (len(w), *w)


@dataclass(frozen=True)
class Quad:
    d: int
    a: Q
    b: Q

    def __add__(self, other):
        if isinstance(other, Quad):
            require(other.d == self.d, 'incompatible fields')
            return Quad(self.d, self.a + other.a, self.b + other.b)
        return Quad(self.d, self.a + other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(self.d, -self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, Quad):
            require(other.d == self.d, 'incompatible fields')
            return Quad(self.d, self.a * other.a + self.d * self.b * other.b,
                        self.a * other.b + self.b * other.a)
        return Quad(self.d, self.a * other, self.b * other)

    __rmul__ = __mul__

    def inverse(self):
        norm = self.a * self.a - self.d * self.b * self.b
        return Quad(self.d, self.a / norm, -self.b / norm)

    def nonnegative(self):
        if self.b < 0:
            return self.a >= 0 and self.a*self.a >= self.d*self.b*self.b
        return self.a >= 0 or self.a*self.a <= self.d*self.b*self.b

    def __le__(self, other):
        return (other - self).nonnegative()

    def __lt__(self, other):
        return not (self - other).nonnegative()

    def text(self):
        if self.d == 13:
            return f'{rat(self.a)} 0 1 {rat(self.b)} 0 1'
        return f'{rat(self.a)} {rat(self.b)} 0 1 0 1'


def rational(d, x):
    return Quad(d, Q(x), Q(0))


def state(d, w):
    patterns = ('3', '31', '313', '3131')
    if d == 41667:
        patterns += ('1', '13', '131', '1313')
    text = ''.join(map(str, w))
    return max((i for i, p in enumerate(patterns, 1) if text.endswith(p)),
               key=lambda i: len(patterns[i-1]), default=0)


@lru_cache(maxsize=None)
def extrema(d, s, parity):
    if d == 462:
        lo = {2: ('-1/2', '1/28'), 4: ('-24/53', '2/53')}.get(s, ('-29/53', '2/53'))
        hi = {1: ('-28/19', '2/19'), 3: ('-29/19', '2/19')}.get(s, ('-1', '1/12'))
    else:
        lo = {2: ('-67/131', '1/262'), 4: ('-228/503', '2/503'),
              5: ('-275/503', '2/503'), 7: ('-64/131', '1/262')}.get(s, ('-1', '2/323'))
        hi = {1: ('-256/193', '2/193'), 3: ('-275/181', '2/181'),
              6: ('-268/181', '2/181'), 8: ('-323/193', '2/193')}.get(s, ('-1', '1/114'))
    result = (Quad(d, *map(Q, lo)), Quad(d, *map(Q, hi)))
    return result[::-1] if parity else result


def cf(w, x):
    for a in reversed(w):
        x = (x + a).inverse()
    return x


def shape(key, prototype):
    match, _, suffix = key
    lo, hi = Q(1, 4), Q(4, 5)
    for digit in prototype[-max(match, len(suffix)):]:
        lo, hi = 1/(digit + hi), 1/(digit + lo)
    return lo, hi


def metadata(name):
    return json.loads((CERTS / f'{name}.meta.json').read_text())


def exact_cuts(meta):
    if 'ratio_cuts' in meta:
        return list(map(Q, meta['ratio_cuts']))
    return [Q(meta['base']) ** k for k in range(meta['low'], meta['high'] + 2)]


def propose(name, work=WORK):
    meta = metadata(name)
    n, bins, types, _ = TABLES[name]
    d = meta['radicand']
    extensions = meta['extensions']
    lines = iter((CERTS / f'{name}.dat').read_text().splitlines())
    header = next(lines).split()
    require(header == list(map(str, (meta['format'], n, len(extensions), meta['low'],
                                      meta['high'], types, len(meta['pairs'])))), 'wrong table header')
    for _ in range(types + len(meta['pairs']) + bins + 1):
        next(lines)
    specs = {i: meta['additional_states'][k] for k, i in meta.get('named_state_ids', {}).items()}
    labels, refs = [], []
    for i, (key, w) in enumerate(zip(meta['keys'], meta['prototypes'])):
        s = state(d, w)
        r = shape(key, w) if i not in specs else tuple(map(Q, specs[i]['r']))
        special = specs.get(i, {}).get('anchor') is not None
        labels.append((s, rat(r[0]), rat(r[1]), int(special)))
        refs.append(Quad(13, Q(-3, 2), Q(1, 2)) if special else extrema(d, s, key[1])[0])
    constants = {0: (0, 0)}
    blocks = []
    sources = meta.get('extension_sources')
    for i, w in enumerate(meta['prototypes']):
        next(lines)  # optional width bound, unused by the Lean checker
        parity, _, _, anchor, count = map(int, next(lines).split())
        for _ in range(count):
            next(lines)
        raw = {}
        for e, v in enumerate(extensions):
            transition = list(map(int, next(lines).split()))
            if transition != [-1]:
                tag = transition[2]
                if tag and tag not in constants:
                    constants[tag] = (i, e)
            if sources is not None and e != 0 and (sources[e] != (i if i in specs else None)):
                continue
            whole = w + v
            if any(''.join(map(str, bad)) in ''.join(map(str, whole)) for bad in meta['forbidden']):
                continue
            for endpoint in extrema(d, state(d, whole), (parity + len(v)) % 2):
                raw.setdefault(cf(v, endpoint), len(raw))
        raw.setdefault(refs[i], len(raw))
        require(len(raw) == count and raw[refs[i]] == anchor, f'{name} side {i}: bad label count')
        blocks.append((labels[i], raw))
    require(next(lines, None) is None, 'extra data')
    work.mkdir(exist_ok=True, parents=True)
    path = work / f'{name}.labels'
    with path.open('w') as f:
        print('EXACT_V2', d, file=f)
        for w in extensions:
            print(*digits(w), file=f)
        for c in exact_cuts(meta):
            print(rat(c), file=f)
        print(len(constants), file=f)
        for k in range(len(constants)):
            print(*constants[k], file=f)
        for label, raw in blocks:
            print(*label, file=f)
            for x in raw:
                print(x.text(), file=f)
    return path


if __name__ == '__main__':
    for table in TABLES:
        print(propose(table))
