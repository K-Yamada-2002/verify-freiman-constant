# Lean verification of the spectral intervals

The results in [Intervals](Intervals.lean) use Perron's
bi-infinite continued fractions as in the [paper](../doc/intervals.tex).

| Paper result | Lean theorem | Conclusion |
|---|---|---|
| Theorem 1.1(i) | `Intervals.Printed.ray_of_table` | $[c_F,\infty)\subseteq L\cap M$ |
| Theorem 1.2 | `Intervals.Printed.below_of_tables` | $I_1\cup I_2\subseteq L\cap M$ |
| Endpoint, without certificate assumptions | `Intervals.freiman_add_nat_mem` | $c_F+k\in L\cap M$ for every $k\in\mathbb N$ |
| Below the ray | `Intervals.intervals_below_cF` | $I_1\cup I_2\subset(-\infty,c_F)$ |
| Interior | `Intervals.common_interior` | $L\cap M$ has nonempty interior below $c_F$ |
| Additional finite check | `Intervals.ray_segment` | $[c_F,6]\subseteq L\cap M$ |
| Original interval | `Intervals.original_interval` | $[4.52578,4.52754]\subseteq L\cap M$ |

The endpoints are exact.

$$
c_F=\frac{2221564096+283748\sqrt{462}}{491993569},\quad
I_1=[4.52173315,4.52762938],\quad I_2=[4.51104888,4.52].
$$

[The appendix theorems](Intervals/Reduction.lean) use the exact words,
central digits, relative bands and interval endpoints in
[Appendices A and B](Intervals/Printed.lean). `Printed.checkSums` checks
the closed tables and the root covers that give $J\subseteq K(a)+K(b)$.
Only 54 rows enter the half-line proof. The two groups of 14 and 10 rows
suffice for the intervals below it. [Intervals/Main.lean](Intervals/Main.lean)
also gives the general versions `Intervals.hall_ray` and
`Intervals.below_hall_ray` for families of checked rows.

[`Intervals.Paper.sound`](Intervals/Paper.lean) takes one Boolean premise,
`p.check w = true`, and derives the two main inclusions, the finite segment
and the row assertions. The Lean kernel checks the mathematical implication.
**Compiled Lean evaluates the concrete certificates.** The large Boolean
evaluation is outside kernel reduction. No external result is added as an axiom.

## Build the proofs

Lean and Mathlib are pinned to 4.32.1. Start in the repository root. Fetch
the Mathlib cache on a fresh checkout. Check that Git works in the same
shell before running Lake. On macOS with a separate Command Line Tools
installation, you can select it for just that shell if the default Git
or C++ compiler is unavailable.

```sh
export DEVELOPER_DIR=/Library/Developer/CommandLineTools
```

Build the project and inspect the theorem statements.

```sh
cd Lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false Intervals/Audit.lean
```

`lake build` checks the mathematical library. It does not replay the
certificates. The [audit](Intervals/Audit.lean) prints theorem signatures
and dependencies. The verification script permits only `propext`,
`Classical.choice` and `Quot.sound`.

For a separate check, the following command replays the declarations of
`Intervals` and its imports into an empty Lean environment. This uses
Lean's kernel again and can take several minutes. It does not evaluate
the concrete table checks.

```sh
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Intervals
```

## Verify the V2 distribution

Run the following commands from `Lean/`. The scripts use Python 3.10 or
later with its standard library. A fresh replay also requires a C++17
compiler supporting signed 128-bit integers. The Lean pipeline does not
need SageMath or an adjacent repository.

```sh
python3 -B scripts/verify.py
```

The default run rebuilds the checkers, audits the proofs, proposes exact
labels and paths, executes all geometry checks and tests 22 corruptions.
It runs four workers by default. Use `--jobs N` to choose 1 to 16 workers.
Each replay worker checks one geometry file at a time.
The generated files live under `generated/paper/` and the final machine
record is `logs/verification.json`.

| Table | States | Ratio bins | Types | State pairs | Adopted cells | Adopted rows |
|---|---:|---:|---:|---:|---:|---:|
| `original` | 22 | 310 | 32 | 484 | 150,040 | 3,437,696 |
| `table` | 26 | 281 | 32 | 676 | 189,662 | 4,247,932 |
| `endpoint` | 32 | 316 | 34 | 1,024 | 152,949 | 3,503,563 |
| Total | | | | 2,184 | 492,651 | 11,189,191 |

A second run can reuse the numeric replay after checking the input,
executable, witness and log hashes, the geometry ranges and the counts from
the adoption bitmaps. It reruns the proof build, axiom audit, label and row
checks, and negative controls.

```sh
python3 -B scripts/verify.py --reuse-replay
```

For development, `python3 -B scripts/verify.py --quick` checks the build,
audit and `Paper.small` only. It skips geometry replay and the corruption
tests. The separate report `logs/quick.json` records that limitation.
Run `python3 -B scripts/test_paper.py` to exercise the appendix reader
and replay log validation with small temporary inputs.

## Results checked by the kernel alone

- [Endpoint](Intervals/Endpoint.lean) proves the identity
  $4+\min K(32113)+\min K(4322)=c_F$, constructs a maximizing sequence
  and proves `Intervals.freiman_mem` and `Intervals.freiman_add_nat_mem`.
- [Maximum](Spectrum/Maximum.lean) proves that the two background maxima
  are exactly $4\sqrt{462}/19$ and $4\sqrt{41667}/181$.
- [Printed](Intervals/Printed.lean) proves coverage of $[c_F,c_F+1]$
  and $I_1\cup I_2$ by the respective chains of printed intervals.
  [Local](Intervals/Local.lean) proves the inward rounding, background
  inequality and noncentral bound for **every** admissible completion
  of **each** printed pair. No input files are needed for these proofs.

The only hypotheses of `Printed.ray_of_filling` and
`Printed.below_of_filling` are the sumset inclusions for the indicated
rows. `Paper.appendix_checks` extracts the corresponding finite tests
from the complete distribution check. `Paper.filled` then supplies the
sumset inclusions, and `Paper.appendices` gives all row assertions.

## Proof and trust boundary

- [Spectrum](Spectrum.lean) defines $L$ by a finite limsup and reuses
  [the definition of $M$](Berstein/Markov.lean) by a finite supremum.
  It proves both background maxima, the uniform noncentral bound,
  the Lagrange construction and the effect of raising the central digit.
- [ClosedTable](ClosedTable.lean) checks exact labels in the two languages,
  interprets the dyadic bounds and proves that adopted intervals have
  realizations by infinite admissible tails.
- [Intervals](Intervals.lean) checks the whole relative interval for
  every initial word pair before imposing the noncentral bound and
  inward rounding. The proof of the ray uses 54 rows of Appendix A.
  All 85 rows give a separate check through 6. Appendix B uses 14 rows
  for the first language and 10 for the second.
- [Proof architecture](PLAN.md) maps the steps to the paper. The
  equivalence of Perron's presentation with the original Diophantine
  definitions, optimality in Theorem 1.1(ii), and the distinction between
  connected components are outside this formalization.

The Python and C++ programs propose data. The Lean predicates verify
their mathematical content. Concrete acceptance relies on the compiler,
runtime, I/O and correspondence of the decoded files and execution logs
with the predicates. [sources.json](sources.json) pins the V2 inputs,
and the report includes the paper, source, binary, proposal and replay
hashes. The [baseline](verification-baseline.json) records a local run.

## Earlier formalizations

The existing [Berstein](Berstein/README.md) and [Freiman](Freiman/README.md)
mathematical libraries still build. The earlier drivers and inputs are
available together at commit `de6d65d` (local tag `lean-v1`). The current
verification command uses [certificates/](../certificates/README.md) and
the two appendices of `doc/intervals.tex`. It has no runtime dependency
on `old/`. `scripts/verify_freiman.py` invokes the V2 verification command.

The [HallRay library](HallRay.lean) includes continued-fraction results
from commit `a584e5620124d23c709e3bbdc66db8b8b0586310` of
[hall-ray](https://github.com/K-Yamada-2002/hall-ray). Its
[MIT license](HallRay/LICENSE) is included here.
