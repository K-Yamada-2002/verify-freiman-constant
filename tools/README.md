# Certificate conversion tools

These SageMath scripts import the current root code and reproduce the saved
Freiman proof inputs. Normal verification reads `certificates/` and does not
import these tools. Run the commands below from the repository root, using
fresh output paths.

## Additional row definitions

```sh
sage -python -B tools/convert_endpoint.py --output /tmp/freiman-endpoint.json
```

This converts the five rows in [data/endpoint.json](data/endpoint.json) into
`certificates/freiman_endpoint.json`. In version 2 of the source file,
`shapes` and `ratio` hold the exact rational intervals in Section 6.2
of the [manuscript](../doc/out/intervals.pdf).
The converter reads decimal strings as fractions and rejects a named
transition if its 56-bit ratio enclosure exceeds the specified target.
Only legacy version 1 sources use automatic padding and enlargement.
See [numeric input regeneration](../certificates/README.md#regenerate-numeric-inputs)
for the `prepare.py` commands.

## Starting intervals and adoption array

```sh
sage -python -B tools/convert_ray.py \
  --metadata certificates/endpoint.meta.json --output /tmp/ray-v2.json \
  --alive-output /tmp/endpoint.alive.bin
```

The direct intervals and their order come from `old/Freiman/certificates/ray.json`.
The 30 revised entrance covers are in [data/entrances.json](data/entrances.json).
Each child gives the two appended words followed by the two relative endpoints.
The converter splits the ordinary ratio bins, remaps `certificates/original.alive.bin`,
adds the five named rows and recomputes the concrete IDs, bins and child
types. Supplying `--source` instead uses the legacy menus in the specified file. The outputs match `certificates/ray.json` and `certificates/endpoint.alive.bin`.
Omit `--alive-output` to write only the interval JSON.

The generated files still require [complete verification](../doc/VERIFICATION.md).
Past experiments remain unchanged in the [archive](../old/README.md).
