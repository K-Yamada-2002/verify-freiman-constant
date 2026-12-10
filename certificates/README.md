# Proof inputs

These files are used by the default [verification command](../doc/VERIFICATION.md#complete-verification).
Run the commands below from the repository root.

## Files

| Files | Meaning |
|---|---|
| `original.dat`, `original.meta.json`, `original.alive.bin` | 48-bit `31313` family: 3,464,816 adopted rows |
| `table.dat`, `table.meta.json`, `table.alive.bin` | 48-bit `31313,13131` family: 4,260,954 adopted rows |
| `endpoint.dat`, `endpoint.meta.json`, `endpoint.alive.bin` | 56-bit Freiman family: 3,551,038 adopted rows |
| `roots.json` | 36 original-language and 28 extended-language starting intervals |
| `freiman_endpoint.json` | Generator definitions for six additional rows and their successors |
| `ray.json` | 85 starting intervals covering $[c_F,6]$, including the exact left endpoint |

The [format guide](../FORMAT.md) defines the numeric records, metadata and
adoption-array indexing. `state_pair_id` encodes `left_id * state_count + right_id`.
`bin` is a table-specific label: explicit `ratio_cuts`, when present, determine
its endpoints; otherwise the label is an exponent of `base`.

## Origin of the adoption arrays

The `original` and `table` arrays are byte-identical to the
[V1 certificates](../old/V1/certificates/README.md).
The Freiman array remaps `original` to the refined grid, giving 3,551,032
ordinary rows, then adds six named rows. All 3,551,038 rows passed fixed-table
replay without deletion; `verify.py` rechecks the whole family on each run.

The six additional rows register 12 named states (IDs 22–33). Rows 0–2 use
lower-tail derivative references; rows 3–5 use $[0;\overline{3}]$.
The saved table has 34 states, 259 extension candidates, 3,275 candidate pairs,
318 ratio bins and 34 relative interval types.

## Regenerate numeric inputs

Use fresh output prefixes:

```sh
sage -python -B prepare.py --output /tmp/markov-original \
  --forbidden 31313 --macro --lower-tail-depth 6 --low -155 --high 154
sage -python -B prepare.py --output /tmp/markov-table
sage -python -B prepare.py --forbidden 31313 --macro \
  --lower-tail-depth 6 --low -155 --high 154 --bits 56 \
  --states certificates/freiman_endpoint.json --output /tmp/freiman-endpoint
```

These commands reproduce the saved `.dat` and `.meta.json` files. They do not
produce adoption arrays or establish closure. The [conversion tools](../tools/README.md)
reproduce `freiman_endpoint.json`, `ray.json` and `endpoint.alive.bin` from the
archived discovery data and the saved ordinary adoption array.
Normal verification does not import these tools or archived source code.

## Freiman starting intervals

All 85 rows are explicit in `ray.json`: 39 direct rows and 46 references to
30 shared entrances, containing 367 child rows. No verification row is added
implicitly from metadata. See the [worked format example](../FORMAT.md#finite-ray-chain-and-entrance-rows).

The first row uses prefixes `32113` and `4322`, central digit 4, and relative
band $[0,1/8]$. Its interval starts exactly at $c_F$ and ends at approximately
$4.527851451356057$; its noncentral bound is about $4.526127759715672$.
Together the rows cover the closed target $[c_F,6]$ in both $M$ and $L$.
