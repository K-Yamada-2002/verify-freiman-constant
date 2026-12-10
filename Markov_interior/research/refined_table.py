"""Explore refinements of a closed successor table.

Run with Sage's Python. The V1 and V2 base tables have the same adoption-row
geometry. An extra row uses the same successor-cover rule, with its own
parameter box, band and derivative reference points. All accepted comparisons
are outward rounded.
"""

from bisect import bisect_left, bisect_right
from collections import defaultdict, deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

from sage.all import AA, QQ, RealIntervalField

OLD = Path(__file__).resolve().parents[1] / 'old'
sys.path.insert(0, str(OLD))
from prepare import (cf_matrix, continuant_bounds, continuant_parameters,
                     evaluate_cf, oriented_tail_endpoints, prefix_state_key,
                     suffix_state)
from proof import Table, union

DIGITS = (1, 2, 3)
RIF = RealIntervalField(160)
EMPTY = (), ()


def range_of(values):
    values = tuple(values)
    return min(values), max(values)


def interval(bounds):
    return RIF(*bounds)


def contains(container, candidate):
    return container[0] <= candidate[0] <= candidate[1] <= container[1]


@lru_cache(maxsize=200_000)
def endpoints(word, extension=()):
    return oriented_tail_endpoints(word, extension)


def ref_scale(extension, parent_ref, child_ref, bounds):
    """Range of the derivative multiplier between the two reference points."""
    a, b, c, d = cf_matrix(extension)
    if parent_ref == evaluate_cf(extension, child_ref):
        return (1 / (c * child_ref + d) ** 2,) * 2
    return range_of(((1 + r * parent_ref) / ((c + r * a) * child_ref + d + r * b)) ** 2
                    for r in bounds)


def map_ratio(ratio, left, right):
    if left[0] == left[1] == right[0] == right[1]:
        return ratio
    return ratio[0] * right[0] / left[1], ratio[1] * right[1] / left[0]


@dataclass(frozen=True)
class Row:
    words: tuple
    shapes: tuple
    refs: tuple
    ratio: tuple
    band: tuple


@dataclass(frozen=True)
class Edge:
    extensions: tuple
    band: tuple
    destination: int | None = None


class Atlas:
    def __init__(self, data, name):
        self.table = Table(data, name)
        t = self.table
        if t.meta.get('periodic_anchor_digit'):
            raise ValueError('The research driver requires lower-endpoint references in the base table')
        self.cuts = tuple(QQ(t.meta['base']) ** k
                          for k in range(t.meta['low'], t.meta['high'] + 2))
        self.bands = tuple(tuple(map(QQ, band)) for band in t.meta['bands'])

    @lru_cache(maxsize=100_000)
    def old_bands(self, left, right, low_bin, high_bin):
        t = self.table
        offset = (left * len(t.ids) + right) * t.B * t.T
        bands = [band for kind, band in enumerate(self.bands)
                 if all(t.bits[offset + b * t.T + kind] for b in range(low_bin, high_bin + 1))]
        return tuple(union(bands))

    @lru_cache(maxsize=None)
    def old_side(self, word, extension, bounds, parent_ref):
        child = word + extension
        t = self.table
        child_id = t.ids.get(prefix_state_key(child, t.meta['memory']))
        if child_id is None:
            return None
        shape = range_of(evaluate_cf(extension[::-1], r) for r in bounds)
        prototype = tuple(t.meta['prototypes'][child_id])
        if not contains(continuant_bounds(prototype, t.meta['memory']), shape):
            return None
        child_ref = endpoints(child)[0]
        return child_id, ref_scale(extension, parent_ref, child_ref, bounds)

    def bands_at(self, row, extensions):
        sides = tuple(self.old_side(*args)
                      for args in zip(row.words, extensions, row.shapes, row.refs))
        if None in sides:
            return ()
        (a, left), (b, right) = sides
        low, high = map_ratio(row.ratio, left, right)
        if low < self.cuts[0] or high > self.cuts[-1]:
            return ()
        first = min(len(self.cuts) - 2, bisect_right(self.cuts, low) - 1)
        last = max(first, bisect_left(self.cuts, high) - 1)
        return self.old_bands(a, b, first, last)

    def destination(self, row, extensions, target):
        multipliers = []
        for word, ext, shape, ref, child, child_shape, child_ref in zip(
                row.words, extensions, row.shapes, row.refs,
                target.words, target.shapes, target.refs):
            if prefix_state_key(word + ext, self.table.meta['memory']) != prefix_state_key(
                    child, self.table.meta['memory']):
                return False
            if not contains(child_shape, range_of(evaluate_cf(ext[::-1], r) for r in shape)):
                return False
            multipliers.append(ref_scale(ext, ref, child_ref, shape))
        return contains(target.ratio, map_ratio(row.ratio, *multipliers))

    def check(self, row, edge, rows):
        if edge.extensions == EMPTY or any(
                any(d not in DIGITS for d in u) or suffix_state(w + u) is None
                for w, u in zip(row.words, edge.extensions)):
            return False
        if edge.destination is None:
            return any(contains(band, edge.band) for band in self.bands_at(row, edge.extensions))
        if not 0 <= edge.destination < len(rows):
            return False
        target = rows[edge.destination]
        return contains(target.band, edge.band) and self.destination(row, edge.extensions, target)


def point_row(words, band):
    r, s, rho = continuant_parameters(*words)
    refs = tuple(endpoints(word)[0] for word in words)
    ratio = rho * ((1 + r * refs[0]) / (1 + s * refs[1])) ** 2
    return Row(words, ((r, r), (s, s)), refs, (ratio, ratio), band)


class Geometry:
    def __init__(self, row):
        self.row = row
        self.ratio = interval(row.ratio)
        self.ref = tuple(RIF(ref) for ref in row.refs)
        self.shapes = tuple(interval(shape) for shape in row.shapes)
        self.width = self.enclose(EMPTY, QQ(1))

    @lru_cache(maxsize=200_000)
    def difference(self, side, x, y):
        if x == y:
            return RIF(0)
        z, r = self.ref[side], self.shapes[side]
        return ((-1) ** len(self.row.words[side]) * RIF(x - y)
                * (1 + r * z) / (1 + r * RIF(x)) * (1 + r * z) / (1 + r * RIF(y)))

    @lru_cache(maxsize=100_000)
    def enclose(self, extensions, cut):
        out = []
        for i, (word, u) in enumerate(zip(self.row.words, extensions)):
            x, y = endpoints(word, u)
            z = endpoints(word)[0]
            out.append((1 - cut) * self.difference(i, x, z) + cut * self.difference(i, y, z))
        return out[0] + self.ratio * out[1]

    def ge(self, first, fcut, second, scut):
        out = []
        for i, (word, u, w) in enumerate(zip(self.row.words, first, second)):
            terms = defaultdict(lambda: QQ(0))
            for x, c in zip(endpoints(word, u), (1 - fcut, fcut)):
                terms[x] += c
            for y, c in zip(endpoints(word, w), (1 - scut, scut)):
                terms[y] -= c
            pos = [[x, c] for x, c in terms.items() if c > 0]
            neg = [[y, -c] for y, c in terms.items() if c < 0]
            value = RIF(0)
            while pos:
                x, a = pos[-1]
                y, b = neg[-1]
                mass = min(a, b)
                value += mass * self.difference(i, x, y)
                if a == mass:
                    pos.pop()
                else:
                    pos[-1][1] -= mass
                if b == mass:
                    neg.pop()
                else:
                    neg[-1][1] -= mass
            assert not neg
            out.append(value)
        return (out[0] + self.ratio * out[1]).lower() >= 0

    def select(self, edges, band):
        """Find an exact connected cover. Approximate order is only a hint."""
        l, h = band
        target_low = self.enclose(EMPTY, l)
        target_high = self.enclose(EMPTY, h)
        candidates = []
        for edge in set(edges):
            low, high = (self.enclose(edge.extensions, v) for v in edge.band)
            if high.upper() >= target_low.lower() and low.lower() <= target_high.upper():
                candidates.append((low, high, edge))
        candidates.sort(key=lambda e: (
            e[0].lower(), e[1].upper(), e[2].extensions, e[2].band,
            -1 if e[2].destination is None else e[2].destination))
        pending = deque()
        previous = {}
        for i, (low, _, edge) in enumerate(candidates):
            if low.lower() > target_low.upper():
                break
            if self.ge(EMPTY, l, edge.extensions, edge.band[0]):
                previous[i] = None
                pending.append(i)
        while pending:
            i = pending.popleft()
            low, high, edge = candidates[i]
            if high.upper() >= target_high.lower() and self.ge(edge.extensions, edge.band[1], EMPTY, h):
                path = []
                while i is not None:
                    path.append(candidates[i][2])
                    i = previous[i]
                return path[::-1]
            for j, (other_low, other_high, other) in enumerate(candidates):
                if other_low.lower() > high.upper():
                    break
                if j in previous or other_high.upper() < low.lower():
                    continue
                if (self.ge(edge.extensions, edge.band[1], other.extensions, other.band[0])
                        and self.ge(other.extensions, other.band[1], edge.extensions, edge.band[0])):
                    previous[j] = i
                    pending.append(j)
        return None

    def inner(self, edge):
        return (self.enclose(edge.extensions, edge.band[0]).upper(),
                self.enclose(edge.extensions, edge.band[1]).lower())

    def outer(self, u):
        return self.enclose(u, QQ(0)).lower(), self.enclose(u, QQ(1)).upper()

    def check_chain(self, band, edges):
        if not edges:
            return False
        first, last = edges[0], edges[-1]
        return (self.ge(EMPTY, band[0], first.extensions, first.band[0])
                and self.ge(last.extensions, last.band[1], EMPTY, band[1])
                and all(self.ge(a.extensions, a.band[1], b.extensions, b.band[0])
                        and self.ge(b.extensions, b.band[1], a.extensions, a.band[0])
                        for a, b in zip(edges, edges[1:])))


def collect(atlas, row, geom, seeds=(), max_depth=24, max_nodes=10_000, projection=None):
    """Collect candidates; the optional point projection only guides pruning."""
    geom = projection or geom
    candidates = list(seeds)
    covered = []
    frontier = deque([EMPTY])
    seen = {EMPTY}
    visited = 0
    left = geom.enclose(EMPTY, row.band[0]).lower()
    right = geom.enclose(EMPTY, row.band[1]).upper()
    rejected = []

    def add(edge):
        low, high = geom.inner(edge)
        if low < high and low <= right and high >= left:
            covered[:] = union([*covered, (low, high)])

    for edge in seeds:
        add(edge)
    while frontier and visited < max_nodes:
        u = frontier.popleft()
        visited += 1
        low, high = geom.outer(u)
        l, h = max(left, low), min(right, high)
        if l > h or any(a <= l <= h <= b for a, b in covered):
            continue
        if u != EMPTY:
            for band in atlas.bands_at(row, u):
                edge = Edge(u, band)
                candidates.append(edge)
                add(edge)
        if any(a <= l <= h <= b for a, b in covered):
            continue
        if sum(map(len, u)) >= max_depth:
            rejected.append(u)
            continue
        widths = [geom.difference(i, *reversed(endpoints(word, ext))) for i, (word, ext)
                  in enumerate(zip(row.words, u))]
        widths[1] *= geom.ratio
        sides = (0, 1) if sum(map(len, u)) < 4 else (int(widths[1].center() > widths[0].center()),)
        for side, digit in product(sides, DIGITS):
            child = list(u)
            child[side] += (digit,)
            child = tuple(child)
            if child not in seen and suffix_state(row.words[side] + child[side]) is not None:
                seen.add(child)
                frontier.append(child)
    return candidates, covered, rejected, visited, len(frontier)


def fixed_point(period):
    a, b, c, d = cf_matrix(period)
    return (a - d + AA((d - a) ** 2 + 4 * c * b).sqrt()) / (2 * c)


def cycle_row(row, entrance, cycle, band):
    """Use a pair of equal-scale periodic references, if the cycle closes."""
    new_words = tuple(w + u for w, u in zip(row.words, entrance))
    if any(suffix_state(w) is None for w in new_words):
        return None
    refs = tuple(fixed_point(period) for period in cycle)
    if ref_scale(cycle[0], refs[0], refs[0], (0, 1)) != ref_scale(
            cycle[1], refs[1], refs[1], (0, 1)):
        return None
    images = [range_of(evaluate_cf(u[::-1], r) for r in shape)
              for u, shape in zip(entrance, row.shapes)]
    shapes = []
    for bounds, period in zip(images, cycle):
        stationary = fixed_point(period[::-1])
        low, high = min(bounds[0], stationary), max(bounds[1], stationary)
        scale = 1 << 42
        shapes.append((QQ((AA(low * scale).floor() - 1, scale)),
                       QQ((AA(high * scale).ceil() + 1, scale))))
    growth = [ref_scale(u, ref, new, shape)
              for u, ref, new, shape in zip(entrance, row.refs, refs, row.shapes)]
    ratio = map_ratio(row.ratio, *growth)
    return Row(new_words, tuple(shapes), refs, ratio, band)


def repeated_blocks(word, max_period=3):
    for size in range(1, max_period + 1):
        for start in range(len(word) - 3 * size + 1):
            block = word[start:start + size]
            end = start + size
            while word[end:end + size] == block:
                end += size
            repeats = (end - start) // size
            if repeats < 3 or (start >= size and word[start - size:start] == block):
                continue
            period = block * 2 if size % 2 else block
            yield (end - start, word[:start], period)


def suggested_cycles(frontier):
    """Propose paired periods observed in unresolved cylinders."""
    candidates = {}
    for left, right in frontier:
        for a, b in product(repeated_blocks(left), repeated_blocks(right)):
            score = min(a[0], b[0])
            base, cycle = (a[1], b[1]), (a[2], b[2])
            key = base, cycle
            candidates[key] = max(score, candidates.get(key, 0))
    return sorted(candidates, key=lambda k: (-candidates[k], sum(map(len, k[1])), k))


def phase(row, geom):
    values = [geom.difference(i, ref, endpoints(word)[0])
              for i, (word, ref) in enumerate(zip(row.words, row.refs))]
    return (values[0] + geom.ratio * values[1]) / geom.width
