"""Compare printed Freiman §§7, 13 with the current tables. Python 3.10+."""
import argparse
import json
import re
import subprocess
import tempfile
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def read(name):
    return json.loads((ROOT / "certificates" / name).read_text())


# Printed pp. 51 and 83. The left word is reversed to read outwards.
MIDDLE = """12/2 11/2 11/3 2/2 2/3 2113/43 2112/43 211311/42111
            211311/42112 21132/42111 21132/42112 2111/43 33/33 212/43 3/3"""
LOWER = "3/3 313/312 321/431 313/313 32112/4322 32113/4323 32113/4322"


def roots():
    ray = read("ray.json")["endpoint"]["rows"]
    for section, words in [(7, MIDDLE), (13, LOWER)]:
        for j, pair in enumerate(words.split(), 1):
            ids = [i for i, r in enumerate(ray, 1) if r["center"] == 4
                   and sorted((r["a"], r["b"])) == sorted(pair.split("/"))]
            if ids:
                print(f"§{section} #{j} {pair} -> ray IDs {ids}")


def family(a, b):
    """Exact full-word match to (13.1), (13.2), (13.3), including the phase."""
    if not a.startswith("32113") or not b.startswith("4322"):
        return None
    a, b = a[5:], b[4:]
    n = 0
    while a.startswith("131213") and b.startswith("313121"):
        a, b = a[6:], b[6:]
        n += 1
    if re.fullmatch("3+", b) and a == "1" + b:
        return n, "A", len(b), 0
    if re.fullmatch("313+", b) and a == "1312" + b[3:]:
        return n, "B", len(b) - 2, 0
    match = re.fullmatch("31(3+)21(3+)", b)
    if match:
        k, p = match.groups()
        if a == "1312" + k + "1" + p:
            return n, "C", len(k), len(p)
    return None


@lru_cache(maxsize=200000)
def bounds(w):
    # No forbidden words. Every infinite tail on {1,2,3,4} lies in [1/5,5/6].
    if not w:
        return Q(1, 5), Q(5, 6)
    lo, hi = bounds(w[1:])
    d = int(w[0])
    return 1 / (d + hi), 1 / (d + lo)


def j4():
    # p.84 lists the left extension from outside in. Here all left extensions
    # are palindromes. The two equal parent words allow swapping the sides.
    printed = "11/12 11/11 2/12 2/11 3/11 2/2 2/3"
    expected = [tuple(sorted(x.split("/"))) for x in printed.split()]
    ray = read("ray.json")["endpoint"]
    row = ray["rows"][4]
    children = ray["entrances"][row["entrance"]]["children"]
    actual = [tuple(sorted(c["append"])) for c in children]
    if (row["a"], row["b"]) != ("313", "313") or expected != actual:
        raise ValueError("J4 list differs")

    def extreme_bounds(word, maximum):
        # Every legal prefix extends by 2 forever. Alternate order therefore
        # gives exact greedy digits. Enclose the remaining tail by bounds().
        for _ in range(16):
            order = "321" if len(word) % 2 == maximum else "123"
            word += next(d for d in order if not (word+d).endswith("31313"))
        return bounds(word)

    def band(pair, ends):
        a, b = ("313" + d for d in pair)
        edges = []
        for maximum in (False, True):
            x, y = extreme_bounds(a, maximum), extreme_bounds(b, maximum)
            edges.append([4 + u + v for u, v in zip(x, y)])
        return [[(1-t)*u + t*v for u, v in zip(*edges)] for t in map(Q, ends)]

    pairs = list(combinations_with_replacement(["11", "12", "2", "3"], 2))
    outer = {k: (x[0], y[1]) for k in pairs for x, y in [band(k, [0, 1])]}
    inner = {k: (x[1], y[0]) for k, c in zip(actual, children)
             for x, y in [band(k, c["band"])]}
    first, last = band(("", ""), row["band"])
    if not (outer["12", "12"][1] < first[0] and last[1] < outer["3", "3"][0]):
        raise ValueError("Unexpected extreme branch")
    for t, key in zip("4.5283 4.5287 4.5291 4.5293 4.5298 4.5302 4.5306".split(), actual):
        value = Q(t)
        if not (first[1] < value < last[0] and inner[key][0] < value < inner[key][1] and
                [k for k, (l, h) in outer.items() if l <= value <= h] == [key]):
            raise ValueError(f"J4 witness failed at {t}")
    l, h = inner["11", "2"]
    u, v = outer["12", "3"]
    if not l < u < v < h:
        raise ValueError("Extra branch not contained")
    print("J4: 7/7 in order, seven separate witnesses, redundant (12,3)")


def alternative():
    # Read the four J6 endpoint strings in p.94, not the rounded sum column.
    for a, b, lo in [("32113", "43233", "4.52795170509"),
                     ("321133", "4323", "4.52808154543")]:
        x, y = bounds(a + "12"*16), bounds(b + "12"*16)
        if not Q(lo) < 4+x[0]+y[0] < 4+x[1]+y[1] < Q(lo)+Q(1, 10**11):
            raise ValueError("J6 endpoint check failed")
    # The two tails are 3131 followed by infinitely many 2's.
    a = "3131" + "2"*16
    l, h = bounds(a)
    w = a[::-1] + "4" + a
    if not Q("4.52804509879090") < 4+2*l < 4+2*h < Q("4.52804509879092"):
        raise ValueError("Unexpected central value")
    for i, d in enumerate(w):
        if d == "3" and 3 + bounds(w[:i][::-1])[1] + bounds(w[i+1:])[1] >= 4+2*l:
            raise ValueError("Competing maximum")
    print("J6: alternative centered representation verified")


def prove_window(A, B, lo, hi):
    """Exclude every centered maximum in [lo,hi] without the specified prefixes."""
    # Compare with c_F exactly by squaring the positive side.
    x = 491993569 * lo - 2221564096
    if not (x > 0 and x*x > 462 * 283748**2 and lo < hi < Q("4.527851451")):
        raise ValueError("Outside the first band")
    stack = [("", "", c) for c in "34"]  # 1,2 give <4. All digits must be <=4.
    hits = 0
    while stack:
        a, b, c = stack.pop()
        l, h = bounds(a)
        r, s = bounds(b)
        if int(c) + l + r > hi or int(c) + h + s < lo:
            continue
        w = a[::-1] + c + b
        if any(int(d) + bounds(w[:i][::-1])[0] + bounds(w[i+1:])[0] > hi
               for i, d in enumerate(w) if d in "34"):
            continue
        if c == "4" and ((a.startswith(A) and b.startswith(B)) or
                         (a.startswith(B) and b.startswith(A))):
            hits += 1
            continue
        if len(w) >= 101:
            raise RuntimeError(f"UNKNOWN at {lo}: {a} | {c} | {b}")
        if h - l >= s - r:
            stack.extend((a + d, b, c) for d in "1234")
        else:
            stack.extend((a, b + d, c) for d in "1234")
    if not hits:
        raise RuntimeError("No surviving target branch")


def witnesses(matches):
    proven = set()
    for line in (HERE / "windows.txt").read_text().splitlines():
        n, code, decimal = line.split()
        # Ckp has single-digit indices in this file. B10 has k=10.
        k, p = (int(code[1]), int(code[2])) if code[0] == "C" else (int(code[1:]), 0)
        key = int(n), code[0], k, p
        a, b = matches[key]
        lo = Q(decimal)
        prove_window(a, b, lo, lo + Q(1, 10**len(decimal.split(".")[1])))
        proven.add(key)
    return proven


def omissions(rows):
    meta = read("endpoint.meta.json")
    if rows != meta["additional_rows"]:
        raise ValueError("Mismatched generator and metadata")
    words = ["".join(map(str, w)) or "-" for w in meta["extensions"]]
    ids = meta["named_state_ids"]
    parents = [(ids[r["states"][0]], ids[r["states"][1]]) for r in rows]
    payload = "\n".join(words + [f"{a} {b}" for a, b in parents]) + "\n"
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "omit"
        subprocess.run(["c++", "-O3", "-std=c++17", "-DMARKOV_INTERIOR_DYADIC_BITS=56",
                        HERE / "omit.cpp", "-o", binary], check=True)
        result = subprocess.run([binary], cwd=ROOT, input=payload, capture_output=True,
                                text=True, check=True)
    active = {a: {} for a, _ in parents}
    for line in result.stdout.splitlines():
        left, u, v, ok = line.split()
        active[int(left)][u.strip("-"), v.strip("-")] = int(ok)
    return [active[a] for a, _ in parents]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit", action="store_true", help="also run the C++ omission tests")
    args = parser.parse_args()
    roots()
    j4()
    alternative()
    spec = read("freiman_endpoint.json")
    rows = spec["rows"]
    matches = {}
    registered = []
    for i, row in enumerate(rows):
        a, b = [spec["states"][s]["word"] for s in row["states"]]
        entries = {}
        for move in row["successors"]:
            u, v = move["append"]
            key = family(a + u, b + v)
            entries[u, v] = key
            if key:
                matches[key] = (a + u, b + v)
        if len(entries) != len(row["successors"]):
            raise ValueError("Repeated pair within a row")
        registered.append(entries)
        counts = [sum(bool(k) and k[1] == f for k in entries.values()) for f in "ABC"]
        print(f"g{i}: {len(entries)} registered, A/B/C {counts} = {sum(counts)}")
    proven = witnesses(matches)
    print(f"{len(matches)} distinct matches, {len(proven)} verified windows")
    if args.omit:
        print("row active fail_on_omission registered_matches_failing with_window without_window")
        distinct = set()
        for i, active in enumerate(omissions(rows)):
            reg = registered[i]
            if not reg.keys() <= active.keys():
                raise ValueError("Inactive registered extension")
            failures = {pair for pair, ok in active.items() if not ok}
            for move in rows[i]["successors"]:
                if move["states"][0] and tuple(move["append"]) not in failures:
                    raise ValueError("A special transition could be omitted")
            shared = {reg[pair] for pair in failures if reg.get(pair)}
            distinct.update(shared)
            print(i, len(active), len(failures), len(shared), len(shared & proven), len(shared - proven))
            print("  Individually removable matches:", sorted(set(filter(None, reg.values())) - shared))
        print("Distinct failing matches, with window, without window:",
              len(distinct), len(distinct & proven), len(distinct - proven))


if __name__ == "__main__":
    main()
