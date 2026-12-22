"""Finite checks for the note on the components below Hall's ray.

Run with python3 -B experiments/nu-components/check.py from the repository.
The certified closure of table.alive.bin is a separate premise, replayed
by sage -python -B verify.py. All comparisons here are rational.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Do not run with -O")

cert = Path(__file__).resolve().parents[2] / "certificates"
meta = json.loads((cert / "table.meta.json").read_text())
adopted = (cert / "table.alive.bin").read_bytes()
assert meta["language"] == "31313,13131"
assert meta["low"] == -140 and meta["high"] == 140
assert "ratio_cuts" not in meta and Q(meta["base"]) == Q(51, 50)
keys, bands = meta["keys"], meta["bands"]
assert len(keys) == 26 and len(bands) == 32
s = keys.index([0, 0, [2, 2]])
t = next(i for i, band in enumerate(bands)
         if tuple(map(Q, band)) == (Q(9,32), Q(11,32)))
assert s == 1 and t == 10
assert len(adopted) == 26**2 * 281 * 32
for j in range(-140,141):
    offset = (((s * 26 + s) * 281 + j + 140) * 32 + t)
    assert adopted[offset] == 1
assert (3 * Q(3,2) / Q(4,3))**2 < 12 < Q(51,50)**140
print("Table SHA256",sha256(adopted).hexdigest())
print("All 281 rows adopted for state pair (1,1) and type 10.")

A, U = "12134431", "131312131311"
B, V = "13123122131312", "12131312"
def cf(word):
    x = Q(0)
    for d in reversed(word):
        x = 1 / (int(d) + x)
    return x

def windows(n, m):
    # The central position is excluded. Only digits 3 and 4 need checks.
    left, right = A + U*n, B + V*m
    z = "2"*8 + left[::-1] + "3" + right + "2"*8
    c = 8 + len(left)
    return {z[i-7:i+8] for i,d in enumerate(z) if i != c and d in "34"}

def upper(w):
    assert len(w) == 15
    return int(w[7]) + cf(w[:7][::-1]) + cf(w[8:])

W = windows(3,3)
# These are consistency checks. Stability for all n,m follows from
# the length-15 factor argument in the note, not from sampling.
for n in range(3,9):
    for m in range(3,9):
        assert windows(n,m) == W
peak = max(map(upper,W))
lower = 3 + cf(A[:6]) + cf(B[:6])
assert len(W) == 20 and peak == Q(321,71)
assert peak < Q("4.5212") < lower
assert 16*Q(41667,181**2) < (Q("4.5212") - Q(1,34**2))**2
print("Central lower bound",lower)
print("Tail bound B_F2 + 1/34^2 < 4.5212.")
print(len(W),"noncentral windows. Max upper bound",peak)
for w in sorted(W):
    print(w[:7]+"["+w[7]+"]"+w[8:], upper(w))
