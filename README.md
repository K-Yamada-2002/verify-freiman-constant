# Verify Freiman Constant

This repository contains the code and certificates for a computer-assisted
proof of interval inclusions in the Lagrange spectrum $L$ and the Markov
spectrum $M$.

## Manuscript

**Intervals in the Lagrange and Markov Spectra** · Koki Yamada

[PDF](doc/out/intervals.pdf) · [LaTeX source](doc/intervals.tex) · [Verification guide](doc/VERIFICATION.md)

The present version is the author's master's thesis.

The manuscript proves $[c_F,\infty)\subseteq L\cap M$ and uses the same covering
argument to exhibit two intervals below Hall's ray. The intervals lie in
distinct connected components of each spectrum.

## Intervals below Hall's ray

Theorem 1.2 gives

```math
[4.51104888,\,4.52]\;\cup\;[4.52173315,\,4.52762938]\;\subseteq\; M\cap L.
```

Both intervals lie strictly below Freiman's constant, $c_F\approx4.527829566$.
The second extends the original interval $[4.52578,4.52754]$ at both ends.
The verifier checks all three targets below $c_F$, together with
$[c_F,6]\subseteq M\cap L$. Section 4.3 of the manuscript proves the full
half-line inclusion by increasing the central digit in the constructions
for $[c_F,c_F+1]$.

The [archived Freiman verifier](old/Freiman/README.md) retains the complete
$[c_F,\infty)\subseteq M\cap L$ proof.

## Quick start

Requires SageMath and a C++17 compiler. From the repository root:

```sh
sage -python -B verify.py --output /tmp/verified.json
```

This regenerates the numeric inputs, replays all 11,189,191 adopted rows in
three fixed tables, and verifies the four interval claims above.
Compilation is automatic; all proof inputs are in `certificates/`.
Success exits with code 0 and prints JSON; any failed check stops with a
nonzero exit code. `--output` also saves the report.

## Lean formalization

The [Lean project](Lean/README.md) formalizes both inclusions in Perron's
description of the spectra. The hypotheses are finite checks of the closed
tables and the sumset covers for the rows in Appendices A and B.

- [`Intervals.Printed.ray_of_table`](Lean/Intervals/Reduction.lean) gives $[c_F,\infty)\subseteq L\cap M$.
- [`Intervals.Printed.below_of_tables`](Lean/Intervals/Reduction.lean) gives $I_1\cup I_2\subseteq L\cap M$.

Lean's kernel checks the implication from acceptance to these conclusions.
It also proves [$c_F\in L\cap M$](Lean/Intervals/Endpoint.lean), all
[printed overlaps](Lean/Intervals/Printed.lean) and the [noncentral bounds](Lean/Intervals/Local.lean)
without a certificate assumption.
Compiled Lean checks the three V2 tables and the initial intervals. Run
`python3 -B scripts/verify.py` from `Lean/` for the full replay and axiom audit.

## Documentation

| Topic | Where |
|---|---|
| Options, verification stages and source-file roles | [Verification guide](doc/VERIFICATION.md) |
| Numeric format and metadata, with examples | [FORMAT.md](FORMAT.md) |
| Saved proof inputs and regeneration commands | [certificates/](certificates/README.md) |
| Generator input examples | [doc/examples/](doc/examples/) |
| Manuscript reading guide and related proofs | [doc/](doc/README.md) |
| Regression tests | [tests/](tests/README.md) |
| Certificate conversion tools | [tools/](tools/README.md) |
| Formal proofs and checker replay | [Lean/](Lean/README.md) |
| Schecker's method and discovery notebooks | [Schecker/](Schecker/README.md) |
| Unchanged previous implementations and experiments | [old/](old/README.md) |
