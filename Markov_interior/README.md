# Markov and Lagrange interval verification

Verifies the three [interval claims below Freiman's constant](../README.md#intervals-below-halls-ray)
and `[c_F,6] subset M intersection L` using the saved certificates.
Requires SageMath and a C++17 compiler (`c++`). Run all commands below from
the repository root.

## Full verification

```sh
sage -python -B Markov_interior/verify.py --output /tmp/markov-v2-verified.json
```

Compilation and input regeneration are automatic. The command checks:

1. Reproduction of the numeric inputs and metadata in `certificates/`.
2. Closure of all three fixed adoption tables: 3,464,816, 4,260,954 and
   3,551,038 adopted rows. Kernels are compiled once per precision (48/56 bits).
3. Starting bands, noncentral bounds and Markov/Lagrange inclusion for the
   three targets below c_F and the closed interval `[c_F,6]`.

No `out/` files or search run are needed. All inputs are in `certificates/`.

Success exits with code 0, prints JSON, and saves the same report to the path
given by `--output`. The report has `passed: true`; any failed check stops
with a nonzero exit code.

| Option | Effect |
|---|---|
| `--tables-only` | Check reproduction and closure of all three tables; omit interval claims |
| `--data PATH` | Read proof inputs from a different directory |
| `--endpoint PREFIX --alive PATH` | Verify only a supplied Freiman table using `certificates/ray.json` |
| `--ray PATH` | With `--endpoint`, select another V2 rows-and-target certificate |

## Files

| File | Role |
|---|---|
| [verify.py](verify.py) | Run the interval verification or a supplied Freiman endpoint table |
| [prepare.py](prepare.py) | Generate numeric input and metadata |
| [kernel.cpp](kernel.cpp) | Verify fixed tables or search by deleting uncertified rows |
| [interval.hpp](interval.hpp) | Outward interval arithmetic |
| [verify_intervals.py](verify_intervals.py) | Check starting bands, noncentral bounds, interval claims, and the exact Freiman endpoint |

See [FORMAT.md](FORMAT.md) for record layouts and worked examples, and
[certificates/README.md](certificates/README.md) for the inputs and generation
commands. The source comments explain the mathematical calculations.

## Individual stages

Append named states during input generation, keeping distinct derivative references
for the same suffix and enumerating all compatible destinations:

```sh
sage -python -B Markov_interior/prepare.py --forbidden 31313 \
  --states Markov_interior/examples/states.json --output /tmp/named-table
```

The exact definitions and name-to-ID mapping are saved in `.meta.json`.
Candidates with the same appended word but different destinations get separate IDs.
See [FORMAT.md](FORMAT.md#named-additional-states) for the input fields and
current transition rules. This command creates numeric input and metadata;
it does not create an adoption array or prove closure.

To also insert row ratio boundaries and relative bands, use
[examples/rows.json](examples/rows.json):

```sh
sage -python -B Markov_interior/prepare.py --forbidden 31313 \
  --states Markov_interior/examples/rows.json --base 3/2 --low -1 --high 0 \
  --grid 4 --output /tmp/refined-table
```

The cuts become `[2/3,3/4,1,5/4,3/2]`, and `[21/128,23/128]` is appended
as interval type 4. Existing `.alive.bin` arrays require transfer to the new
dimensions; this command writes only `.dat` and `.meta.json`.

Use [examples/successors.json](examples/successors.json) to also register explicit
append pairs such as `31/321`, with optional named destinations:

```sh
sage -python -B Markov_interior/prepare.py --forbidden 31313 \
  --states Markov_interior/examples/successors.json --output /tmp/successor-table
```

These pairs use flag 0 independently of `--length` and `--lower-tail-depth`.
The source row's appends and destinations must pass legality, suffix-key, and
whole-interval `r` checks. The command still creates no adoption array.

To enter an ordinary state without appending digits, use
`{"append": ["1", ""], "states": [null, {"ordinary": true}]}`; see
[examples/ordinary_successor.json](examples/ordinary_successor.json).
An omitted/null destination still keeps the current state for an empty word.

Use `prepare.py --bits 56` for denominator `2^56`. The default is `2^48`,
with unchanged saved inputs. Compile its matching kernel with:

```sh
c++ -O3 -std=c++17 -pthread -DMARKOV_INTERIOR_DYADIC_BITS=56 \
  Markov_interior/kernel.cpp -o /tmp/markov-kernel-56
```

The 56-bit header is `FREIMAN_DYADIC_GRAPH_V2_D56`; a kernel rejects a different
precision tag. `verify.py` reads `dyadic_bits` from metadata and regenerates
and compiles at that precision, supporting 48/56-bit tables in the same run.

Replay one fixed adoption table directly:

```sh
c++ -O3 -std=c++17 -pthread Markov_interior/kernel.cpp -o /tmp/markov-kernel
/tmp/markov-kernel Markov_interior/certificates/table.dat /tmp/table-replay.json \
  Markov_interior/certificates/table.alive.bin
```

This checks finite-table closure and assumes the numeric input was generated
correctly. C++ exit codes: 0 for closure verified, 1 for coverage not certified,
2 for invalid input or I/O error.

Search from all candidate rows by omitting the adoption array:

```sh
/tmp/markov-kernel Markov_interior/certificates/table.dat /tmp/table-search.json
# Or stop after at most five complete rounds:
/tmp/markov-kernel Markov_interior/certificates/table.dat /tmp/table-search.json --round-limit 5
```

Each round uses the current family unchanged and deletes uncertified rows
together at the end. It writes `/tmp/table-search.json` and
`/tmp/table-search.json.alive.bin`. The latter has the same layout as the
fixed adoption arrays and can be replayed with the command above.

| Search result | JSON `status` | Exit code |
|---|---|---:|
| Nonempty family, no deletions in the last round | `passed` | 0 |
| All candidates deleted | `empty` | 1 |
| Round limit reached before closure was certified | `round_limit` | 3 |

Only `passed` sets `closed_family_found: true`. `round_counts` includes the
initial count and the count after each round; `[9,4,1,1]` means stability was
confirmed in round 3. Partial output is saved but is not a closure certificate.
An empty result concerns only the supplied finite candidates and this coverage
test; it does not prove that a mathematical interval cannot be filled.

Run the interval stage separately:

```sh
sage -python -B Markov_interior/verify_intervals.py --output /tmp/markov-intervals.json
```

This stage checks all four targets assuming closure; it does not replay the tables.
Use the full verification command to check both parts together.

## Regression tests

```sh
python3 -B -m unittest discover -s Markov_interior -p test_kernel.py -v
```

These test the C++ checker using small exact toy geometries.

Test explicit state ranges and derivative references with SageMath:

```sh
sage -python -B -m unittest discover -s Markov_interior -p test_prepare.py -v
```

## V1 archive

[old/README.md](old/README.md) documents the unchanged V1 verifier, including
search and independent audits. Its [proof exposition](old/PROOF.md) and
[format guide](old/FORMAT.md) remain available there.
