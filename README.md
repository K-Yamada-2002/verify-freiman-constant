# Verify Freiman Constant

Exact finite certificate checks, combined with continued-fraction limit and
block-gluing arguments, prove interval inclusions in the Markov spectrum $M$
and the Lagrange spectrum $L$.

## Preliminary draft

**Intervals in the Lagrange and Markov Spectra** · Koki Yamada · December 12, 2026

[Read the PDF](doc/out/intervals.pdf) · [LaTeX source](doc/intervals.tex) · [Verification guide](doc/VERIFICATION.md)

This English draft presents a computer-assisted proof of
$[c_F,\infty)\subseteq L\cap M$ and of the two interval inclusions below.
The exposition is still in progress. The [current certificates](certificates/README.md) use the 141 ordinary
extension pairs and five additional rows described in
[Section 6 of the thesis](doc/out/masters_thesis.pdf). The preliminary
draft records the earlier six-row computation.

## Intervals below Hall's ray

The main interior-interval results are

```math
[4.51104888,\,4.52]\;\cup\;[4.52173315,\,4.52762938]\;\subseteq\; M\cap L.
```

Both intervals lie strictly below Freiman's constant, $c_F\approx4.527829566$.
The second extends the original interval $[4.52578,4.52754]$ at both ends.
The current verifier checks all three targets below $c_F$, together with
$[c_F,6]\subseteq M\cap L$.

The [archived Freiman verifier](old/Freiman/README.md) retains the complete
$[c_F,\infty)\subseteq M\cap L$ proof. The [Lean project](Lean/README.md)
proves checker soundness for the original interior interval and the full
Freiman half-line in $M$; its concrete certificates are checked by executing the checkers.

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

## Documentation

| Topic | Where |
|---|---|
| Options, verification stages and source-file roles | [Verification guide](doc/VERIFICATION.md) |
| Numeric format and metadata, with examples | [FORMAT.md](FORMAT.md) |
| Saved proof inputs and regeneration commands | [certificates/](certificates/README.md) |
| Generator input examples | [doc/examples/](doc/examples/) |
| Mathematical papers and proofs | [doc/](doc/README.md) |
| Regression tests | [tests/](tests/README.md) |
| Certificate conversion tools | [tools/](tools/README.md) |
| Formal proofs and checker replay | [Lean/](Lean/README.md) |
| Schecker's method and discovery notebooks | [Schecker/](Schecker/README.md) |
| Unchanged previous implementations and experiments | [old/](old/README.md) |
