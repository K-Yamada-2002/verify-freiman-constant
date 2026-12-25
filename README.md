# Intervals in the Lagrange and Markov Spectra

Koki Yamada · Kyoto University

[arXiv:2612.39774](https://arxiv.org/pdf/2612.39774) · [Repository PDF](doc/out/intervals.pdf) · [LaTeX source](doc/intervals.tex) · [Verification guide](doc/VERIFICATION.md) · [Lean formalization](Lean/README.md)

## Intervals below Hall's ray

The Lagrange spectrum $L$ and the Markov spectrum $M$ both have nonempty
interior below Hall's ray. More precisely, Theorem 1.2 gives

```math
[4.51104888,\,4.52]\;\cup\;[4.52173315,\,4.52762938]\;\subseteq\; L\cap M.
```

These intervals, denoted by $I_2$ and $I_1$ from left to right, lie in
distinct connected components of each spectrum.
The same covering method gives a computer-assisted proof of Freiman's
result $[c_F,\infty)\subseteq L\cap M$, where $c_F=4.527829566\ldots$.

## Quick start

To reproduce the computations in Appendix D, install SageMath and a C++17
compiler with signed 128-bit integer support. From the repository root, run

```sh
sage -python -B verify.py
```

If `sage` does not support `-python`, run `python3 -B verify.py` in an
environment where `import sage.all` succeeds.

The verifier compiles the C++ checker, regenerates the numerical inputs
and checks all 11,189,191 adopted rows in the [three tables](certificates/README.md).
It then checks the finite conditions for $I_1$, $I_2$, the original
interval $[4.52578,4.52754]\subset I_1$ and $[c_F,6]$. Section 4.3 extends
the result to the full half-line by increasing the central digit.

On success the verifier exits with code 0 and prints a JSON report with
`"passed": true` at the top level. Add `--output /tmp/verified.json` to save it.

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
