# Unchanged historical implementations

The archived implementations and certificates retain their original contents.
Current sources are at the repository root. Regression tests are in `tests/`
and active conversion tools are in `tools/`.

| Directory | Contents |
|---|---|
| `Freiman/` | Previous complete `[c_F,infinity)` verifier and its certificates |
| `doc/` | Japanese proof accompanying the Freiman verifier ([PDF](doc/out/lemma2_schecker.pdf) · [TeX](doc/lemma2_schecker.tex)) |
| `V1/` | V1 interior-interval verifier, tests and certificates |
| `Markov_interior/` | Pre-move V2 snapshot, including past experiments in `research/` |
| `misc/` | Supporting notebooks for classical proofs |

The V2 snapshot is retained because historical experiments import its exact
generators and rely on its directory layout. Its `old` link points to `../V1`.
The `Lean`, `Schecker` and `out` links preserve shared relative paths
without editing archived sources. Historical README commands are preserved
as records; commands using the former root layout can be run from `old/`.

Run these from the current repository root:

```sh
python3 -B -S old/Freiman/verify.py
sage -python -B old/V1/verify.py
sage -python -B -m unittest discover -s old/V1 -p 'test_*.py' -v
```

For a historical experiment, use its original layout:

```sh
cd old
sage -python -B Markov_interior/research/search_endpoint.py --help
```

The [master's thesis](../doc/out/masters_thesis.pdf) proves the full half-line
inclusion using the current verifier's finite checks. The archived
[Freiman verifier](Freiman/README.md) records the SHA-256 hash of the
earlier proof's TeX source and checks that it stays unchanged during the run.
To run it independently, copy `old/Freiman/` and `old/doc/` into the same
directory and run `python3 -B -S Freiman/verify.py` there.

## Intervals below Hall's ray

For the current claims and commands, see the [root README](../README.md#intervals-below-halls-ray).
This heading preserves links from the historical V2 README.
