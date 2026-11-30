# Markov interior input generation

[prepare.py](prepare.py) generates V2 numeric input and matching JSON metadata.
Run it with SageMath's Python from the repository root:

```sh
sage -python -B Markov_interior/prepare.py --output /tmp/markov-v2
```

The output files are `/tmp/markov-v2.dat` and `/tmp/markov-v2.meta.json`.
The default language forbids `31313` and `13131`. Use `--lower-tail-depth`
to set the maximum length of candidates following the minimizing tail.
The source comments describe each section and include complete small examples.

V2 omits the V1 header's `root` and the two fixed eta intervals in each
transition. Metadata uses `lower_tail_depth` and omits the old root and
return-length settings. [verify.py](verify.py) orchestrates regeneration,
table replay, and the interval proof. [verify_intervals.py](verify_intervals.py)
checks the initial rows' states, denominator ratios, derivative bins,
adopted types, and relative-band coverage, then computes exact real intervals
and retains the part above a verified bound at all noncentral positions.
Tail extrema are evaluated as exact periodic continued fractions in SageMath.
Overlapping or touching retained intervals are merged exactly within each
family. Exact inward rounding and a positive margin above the legal-sequence
upper bound check the conditions of the block-gluing argument for Lagrange
inclusion. Bounded offsets from copied centers recover original local values;
at distances tending to infinity, legal windows give an upper limit at most
the legal-sequence bound. The three target intervals are
checked again after rounding, including strict separation below Freiman's
constant. The V2 `kernel.cpp` currently contains only its argument and file-I/O
scaffold; numeric parsing, coverage checking, and the full verification run
remain unfinished.

Compile the kernel scaffold with:

```sh
c++ -O3 -std=c++17 -pthread Markov_interior/kernel.cpp -o /tmp/markov-kernel
```

Its command forms are `input.dat report.json` for search,
`input.dat report.json adopted.alive.bin` for verification, and
`input.dat report.json --round-limit N` for bounded search. It currently opens
the input files and writes a `not_implemented` report, then exits with code 3.
It does not yet parse the numeric contents or produce a closed-family certificate.

To run the interval stage and save its report:

```sh
sage -python -B Markov_interior/verify_intervals.py --output /tmp/markov-intervals.json
```

The same JSON is printed to stdout. Exact rational and algebraic values are
stored as strings, such as `1/3` or `4/19*sqrt(462)`. The report includes the
three interval claims, merged intervals, noncentral upper-bound records, and
gluing margins. It is conditional on fixed-table closure: this
command does not replay the adoption tables. [verify.py](verify.py) performs
that step before calling the interval stage, once the V2 coverage checker is implemented.

The current V2 inputs are in [certificates/](certificates/README.md), which
is the default data directory of the new verifier. The adoption arrays retain
the original contents, and the numeric inputs and metadata have been regenerated
with the new generator. The roots certificate uses `state_pair_id` for the
combined left/right state ID.

## Original verifier

[old/](old/) contains the complete V1 verifier, its documentation, and its
proof certificates. Run it from the repository root:

```sh
sage -python -B Markov_interior/old/verify.py --output /tmp/markov-v1-verified.json
```

Run its regression suite with:

```sh
sage -python -B -m unittest discover -s Markov_interior/old -p 'test_*.py' -v
```

The original [proof](old/PROOF.md), [format guide](old/FORMAT.md), and
[README](old/README.md) are included in that snapshot.
