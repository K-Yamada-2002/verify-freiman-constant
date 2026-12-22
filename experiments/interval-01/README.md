# Ordinary table comparison

All files in this folder are experimental. The input with the wider interval must be paired with its own adoption array. The normal verifier regenerates the narrower input. Do not replace the repository certificates with these files.

## Section 6.1 of the [manuscript](../../doc/out/intervals.pdf)

To repeat the comparison with the 141 short pairs, run these commands
from the repository root. The local copy of the generator still defaults
to longer extensions, so both commands explicitly set the depth to zero.

```sh
src=experiments/interval-01
out=$(mktemp -d)
sage -python -B "$src/prepare_01.py" --output "$out/original" \
  --forbidden 31313 --low -155 --high 154 --lower-tail-depth 0
sage -python -B "$src/prepare_01.py" --output "$out/table" --lower-tail-depth 0
c++ -std=c++17 -O3 -pthread "$src/fast.cpp" -o "$out/fast"
"$out/fast" "$out/original.dat" "$out/trial1.json" 3
"$out/fast" "$out/table.dat" "$out/trial2.json" 3
```

With the wider interval both searches reach zero rows, in rounds 85 and
44 respectively. The matching controls with the narrower interval are
the [ordinary certificates](../../certificates/README.md).

## Earlier experiment with longer extensions

The saved results, checksums and instructions below refer to revision
`c75c15c`, including its generator and certificates.

The only mathematical change in `prepare_01.py` is the starting interval for the reversed suffix in `state_r_bounds`. The parameters, state keys, extension choices, reference tails, relative intervals, ratio cuts and 48-bit precision stay fixed. Compare `prepare_01.py` against `../../prepare.py` to inspect the change. The default metadata omits the starting interval. The generated numeric inputs differ.

| Files | Forbidden words | Starting interval |
| --- | --- | --- |
| control1 | 31313 | [1/4, 4/5] |
| trial1 | 31313 | [0, 1] |
| control2 | 31313, 13131 | [1/4, 4/5] |
| trial2 | 31313, 13131 | [0, 1] |

Each search starts from all candidate rows and deletes failed rows simultaneously until stable or empty. The local driver `fast.cpp` uses the repository kernel's state data, mapping of ratios to bins and one-sided endpoint differences. It caches merged bands and knot tests, skips cells with unchanged successor unions, and checks disjointness at a common point of the parameter box to prune edges. It checks both uniform inequalities for every accepted direct edge. Each round also checks a sample of recomputed cells against the original `check_cell`. The last stable round is included in the counts. For independent closure replay use the unmodified repository kernel on each final mask and the matching numeric input. Closure does not establish maximality or reproduce the spectral inclusion proof.

`summary.json` compares the masks at matching row indices. The saved ordinary masks came from an earlier search. The comparison isolating the change of interval is `control_to_trial`. The columns of `rounds.csv` give the number left after each round, starting at round zero. The optional band counts check whether all adopted types together still cover the relative band at the recorded state pair and ratio bin of each original entry in `certificates/roots.json`. They do not test other entries or new covers by successors.

### Reproduction

Start in the repository root. The commands write to `output/interval-01/` and can overwrite earlier results. The input generator requires SageMath. Use Python 3.10 or later for the comparison.

```sh
mkdir -p output/interval-01
cd output/interval-01
src=../../experiments/interval-01
sage -python -B "$src/prepare_01.py" --output original --forbidden 31313 --macro --lower-tail-depth 6 --low -155 --high 154
sage -python -B "$src/prepare_01.py" --output table
(cd "$src" && shasum -a 256 -c sources.sha256)
c++ -std=c++17 -O3 -pthread "$src/fast.cpp" -o fast
c++ -std=c++17 -O3 -pthread ../../kernel.cpp -o kernel
./fast ../../certificates/original.dat control1.json 2
./fast ../../certificates/table.dat control2.json 2
./fast original.dat trial1.json 3
./fast table.dat trial2.json 3
sh "$src/replay.sh" trial1 trial2
python3 "$src/compare.py"
```

The last argument of `fast` sets the worker count. For a slower comparison use `./kernel original.dat full1.json` or `./kernel table.dat full2.json` to recompute a search from scratch. For the preliminary timing variants, run `python3 "$src/preliminary/memoize.py"` followed by `python3 "$src/preliminary/fast.py"`. Both write to `output/interval-01/preliminary/`.

### Observations

Both control masks match the saved certificates byte for byte. Trial 1 stabilizes at round 74 with 3,416,306 rows. The unmodified kernel passed all 3,416,306 rows in fixed-table mode. Trial 2 reaches zero rows at round 44. The empty result describes this finite search only.

From the same output directory, run `sage -python -B "$src/plot.py"` to render the counts, and `sage -python -B "$src/direct_313.py"` for the direct band check at (313,313). This last check uses the wider state bounds and tests both bins adjacent to 1. It does not run a new noncentral bound check.
