# Proof inputs

These files are used by the default [verification command](../doc/VERIFICATION.md#complete-verification).
Run the commands below from the repository root.

## Files

| Files | Meaning |
|---|---|
| `original.dat`, `original.meta.json`, `original.alive.bin` | 48-bit `31313` family: 3,437,696 adopted rows |
| `table.dat`, `table.meta.json`, `table.alive.bin` | 48-bit `31313,13131` family: 4,247,932 adopted rows |
| `endpoint.dat`, `endpoint.meta.json`, `endpoint.alive.bin` | 56-bit Freiman family: 3,503,563 adopted rows |
| `roots.json` | 14 original-language and 10 extended-language starting intervals |
| `freiman_endpoint.json` | Generator definitions for five additional rows and their successors |
| `ray.json` | 85 starting intervals covering $[c_F,6]$, including the exact left endpoint |

The [format guide](../FORMAT.md) defines the numeric records, metadata and
adoption-array indexing. `state_pair_id` encodes `left_id * state_count + right_id`.
`bin` is a table-specific label: explicit `ratio_cuts`, when present, determine
its endpoints; otherwise the label is an exponent of `base`.

## Origin of the adoption arrays

The two ordinary searches start from all candidate rows. Each uses the 141
pairs of words with total length 1–3, including pairs with an empty side.
The `original` search stabilized in 164 rounds and `table` in 73, counting
the last unchanged round. Both masks passed independent replay in `kernel.cpp`.
The entries of `roots.json` are ordered as in Appendix B of the manuscript.

The Freiman table splits the 310 ratio bins of `original` at six additional
endpoints. Copying the adopted ordinary rows to the refined grid gives
3,503,558 rows. Adding five rows gives 3,503,563. Rows 0–2 use minimizing
tails and rows 3–4 use $[0;\overline{3}]$ on both sides. Rows 1 and 2 both
enter row 4. The table has 32 state IDs, 316 ratio bins and 34 relative intervals.

Section 6.2 of the [manuscript](../doc/out/intervals.pdf) gives the exact
decimal bounds stored as fractions in `freiman_endpoint.json`. Rows 3 and 4
share both mathematical states, with $R_\zeta=[0.30277,0.30281]$ on both
sides. Their ratio intervals are $[8.43192,8.43193]$ and $[8.42597,8.42598]$.
Separate IDs keep their successor lists distinct. The numeric checker
rounds bounds outwards at 56 bits.

The 360 pairs in `endpoint.dat` consist of 141 ordinary pairs and five
separate lists of 69, 56, 56, 18 and 20 pairs. Source-specific transition
records prevent the longer extensions from entering the ordinary search.
The finite covers of initial intervals in `ray.json` are checked separately.

## Regenerate numeric inputs

Use fresh output prefixes:

```sh
sage -python -B prepare.py --output /tmp/markov-original \
  --forbidden 31313 --low -155 --high 154
sage -python -B prepare.py --output /tmp/markov-table
sage -python -B prepare.py --forbidden 31313 --local-successors \
  --low -155 --high 154 --bits 56 \
  --states certificates/freiman_endpoint.json --output /tmp/freiman-endpoint
```

These commands reproduce the saved `.dat` and `.meta.json` files. They do not
produce adoption arrays or establish closure. The [conversion tools](../tools/README.md)
reproduce `freiman_endpoint.json`, `ray.json` and `endpoint.alive.bin` from the
discovery data in `tools/data/` and the saved ordinary adoption array.
Normal verification does not import these tools or archived source code.

## Freiman starting intervals

All 85 rows are explicit in `ray.json`: 39 direct rows and 46 references to
30 shared entrances, containing 343 child rows. No verification row is added
implicitly from metadata. See the [worked format example](../FORMAT.md#finite-ray-chain-and-entrance-rows).

The first row uses prefixes `32113` and `4322`, central digit 4, and relative
band $[0,1/8]$. Its interval starts exactly at $c_F$ and ends at approximately
$4.527851451356057$; its noncentral bound is about $4.526127759715672$.
Together the rows cover the closed target $[c_F,6]$ in both $M$ and $L$.
