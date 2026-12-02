# Markov interior input generation

[prepare.py](prepare.py) generates V2 numeric input and matching JSON metadata.
Run it with SageMath's Python from the repository root:

```sh
sage -python -B Markov_interior/prepare.py --output /tmp/markov-v2
```

The output files are `/tmp/markov-v2.dat` and `/tmp/markov-v2.meta.json`.
The default language forbids `31313` and `13131`. Use `--lower-tail-depth`
to set the maximum length of candidates following the minimizing tail.
The [V2 format guide](FORMAT.md) describes the record layout and metadata with
complete small examples, adoption-array indexing, and a comparison with V1.
The source comments also describe each section.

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
constant. The V2 `kernel.cpp` currently reads all numeric sections into
structures and vectors, checking record shapes, bounds, flags, and ID ranges.
It reads the adoption array, checks its length, and decodes each adopted row
into left state, right state, bin exponent, and interval type before calling
the coverage checker. `active_children` enumerates legal
extension pairs and child types adopted in every required derivative-ratio
bin, using outward integer bounds and exact cancellation of equal positive
constant tags. `merge_child_bands(children, data.bands)` joins overlapping or
touching relative bands within each extension pair, preserving every gap
and keeping different pairs separate. `endpoint_difference` bounds differences
in the common unit `|F_a'(xi_a)|`, cancelling shared endpoint IDs before
interval evaluation. `endpoint_geq` certifies endpoint order uniformly over
the parent's parameter box. `check_cell` connects children only after a
uniformly certified overlap, then checks that one connected component reaches
both target endpoints. A shared parent knot also certifies overlap. Every
child remains available for direct pair comparisons if these knot connections
do not suffice. All adopted types sharing a state pair and bin reuse this
graph. Tail differences and counts of excluded rows are prepared once.
Verification keeps the adoption array fixed and rejects the first uncovered
adopted row; it never deletes rows or repairs the supplied family.

[interval.hpp](interval.hpp) contains the interval arithmetic and keeps its
integer representation private. Mathematical expressions use `+`, `-`, `*`,
and `/`; `Interval::point(1)` means exactly 1. The input adapter
`Interval::from_numerators(lo, hi)` reads bounds over `2^48`, and
`lower_numerator()` / `upper_numerator()` export outward bounds in that format.
`is_nonnegative()` certifies the sign of a whole interval.
The combined product/quotient and weighted-sum helpers preserve the existing
rounding order. A future arithmetic backend can implement this same interface
without changing the continued-fraction formulas.

To run the complete V2 verification, including input regeneration, both fixed
tables, and the three interval claims:

```sh
sage -python -B Markov_interior/verify.py --output /tmp/markov-v2-verified.json
```

Use `--tables-only` to check finite-table closure without making interval
claims. For a direct C++ replay, compile and run:

```sh
c++ -O3 -std=c++17 -pthread Markov_interior/kernel.cpp -o /tmp/markov-kernel
/tmp/markov-kernel Markov_interior/certificates/table.dat /tmp/table-replay.json \
  Markov_interior/certificates/table.alive.bin
```

The fixed-family report records `closed_family_found`, adopted and checked row
counts, checked cells, and the first failed row (or `null`). Exit codes are
0 for verified nonempty closure, 1 for an uncovered adopted row, and 2 for an
invalid input or I/O error. The command forms `input.dat report.json` and
`input.dat report.json --round-limit N` still represent unfinished search;
they write `not_implemented`, keep `closed_family_found=false`, and exit 3.
The standalone C++ replay assumes the numeric bounds have their declared
meaning. `verify.py` first regenerates and compares the numeric input and
metadata, establishing that connection to `prepare.py`.

Run the focused C++ regression tests with:

```sh
python3 -B -m unittest discover -s Markov_interior -p test_kernel.py -v
```

These use exact toy interval geometries to test overlap, endpoint contact,
one-unit gaps, destination adoption, malformed arrays, and search status.

To run the interval stage and save its report:

```sh
sage -python -B Markov_interior/verify_intervals.py --output /tmp/markov-intervals.json
```

The same JSON is printed to stdout. Exact rational and algebraic values are
stored as strings, such as `1/3` or `4/19*sqrt(462)`. The report includes the
three interval claims, merged intervals, noncentral upper-bound records, and
gluing margins. It is conditional on fixed-table closure: this
command does not replay the adoption tables. [verify.py](verify.py) performs
that step before calling the interval stage.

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
