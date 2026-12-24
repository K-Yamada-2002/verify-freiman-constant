# Verification and source guide

Sections 6.1–6.2 of the [manuscript](out/intervals.pdf) describe
the tables. The two ordinary tables use 141 extension pairs. In the
refined table, `--local-successors` restricts the five additional rows to
their own lists and keeps the ordinary candidates unchanged.

Sections 6.3–6.4 explain the noncentral bounds and the checks on the initial
intervals. Appendix D connects these checks to the [certificate files](../certificates/README.md).

The verifier checks the [two intervals of Theorem 1.2](../README.md#intervals-below-halls-ray)
and the original interval $[4.52578,4.52754]\subset I_1$.
It also uses 85 initial intervals to verify $[c_F,6]\subseteq L\cap M$.
The 54 listed in Appendix A already cover $[c_F,c_F+1]$. Section 4.3
uses their realizations to obtain the full half-line by increasing the central digit.

The [Lean verification](../Lean/README.md) reads the same V2 tables and
checks the initial intervals against Appendices A and B. The kernel verifies
the implication from the finite tests to both inclusions in Perron's
description of $L$ and $M$. To run the compiled checks and audit the
theorems, use `python3 -B scripts/verify.py` from `Lean/`. The commands
below describe the separate SageMath and C++ verifier.

Verification requires SageMath and a C++17 compiler (`c++`) with signed
128-bit integer support.
Run the commands below from the repository root.

## Complete verification

```sh
sage -python -B verify.py --output /tmp/verified.json
```

If your SageMath installation does not support `sage -python`, use a Python
environment where `import sage.all` succeeds. In that environment, replace
`sage -python` with `python3` throughout this guide. For the full check, run

```sh
python3 -B verify.py --output /tmp/verified.json
```

`verify.py` runs these steps in order:

1. Regenerate each numeric input and its metadata, then compare them with the saved files.
2. Compile the C++ checker at the required 48/56-bit precision and replay every
   adopted row in all three tables. A cover that cannot be certified fails
   verification; no rows are deleted.
3. Check concrete starting words, adopted bands, noncentral bounds, exact interval
   coverage and the conditions for Lagrange gluing.

The inputs are in `certificates/`; no search or working files are needed.
Success exits with code 0 and prints JSON with `"passed": true`. `--output` saves
that report as well. Any failed check stops with a nonzero exit code.

## Other verification modes

| Option | Effect |
|---|---|
| `--tables-only` | Regenerate and replay all three tables; omit interval claims |
| `--data DIR` | Use another directory containing all three tables, `roots.json` and `ray.json` |
| `--endpoint PREFIX --alive PATH` | Check only the supplied Freiman table and its intervals |
| `--ray PATH` | With `--endpoint`, use another interval certificate; default: `certificates/ray.json` |

For example, check just the saved Freiman table:

```sh
sage -python -B verify.py --endpoint certificates/endpoint \
  --alive certificates/endpoint.alive.bin --output /tmp/freiman.json
```

For interval checks alone:

```sh
sage -python -B verify_intervals.py --output /tmp/intervals.json
```

This checks all four targets but assumes table closure. It does not replace
complete verification with `verify.py`.

## Source files

| File | Role |
|---|---|
| [verify.py](../verify.py) | Runs regeneration, compilation, table replay and interval checks; produces the combined report |
| [prepare.py](../prepare.py) | Generates numeric bounds in `.dat` and settings and IDs in `.meta.json` |
| [kernel.cpp](../kernel.cpp) | Checks each adopted row's successor cover; also searches by deleting rows whose cover is not certified |
| [interval.hpp](../interval.hpp) | Implements outward-rounded interval arithmetic and overflow checks for C++ |
| [verify_intervals.py](../verify_intervals.py) | Checks starting words, adopted bands, noncentral bounds, interval unions and Lagrange gluing |

## Data generation and search

The [certificate guide](../certificates/README.md) gives regeneration commands.
[FORMAT.md](../FORMAT.md) explains the numeric records and metadata, with
[input examples](examples/). [tools/](../tools/README.md) contains the conversion helpers.

To replay or search the saved 48-bit table directly:

```sh
c++ -O3 -std=c++17 -pthread kernel.cpp -o /tmp/markov-kernel
# Replay a fixed adoption array:
/tmp/markov-kernel certificates/table.dat /tmp/replay.json certificates/table.alive.bin
# Search from all candidates, for at most five rounds:
/tmp/markov-kernel certificates/table.dat /tmp/search.json --round-limit 5
```

Direct C++ replay checks closure, assuming the numeric input is correct.
Search writes `/tmp/search.json` and `/tmp/search.json.alive.bin`; only
`status: passed` certifies closure. Reaching the round limit does not.
Interval claims still require the interval checks.

Regression-test commands are in [tests/](../tests/README.md).
The complete Freiman half-line and previous implementations remain available
through the [archive guide](../old/README.md).
