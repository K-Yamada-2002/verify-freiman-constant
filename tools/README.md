# Certificate conversion tools

These SageMath scripts import the current root code and reproduce the saved
Freiman proof inputs. Normal verification reads `certificates/` and does not
import these tools. Run the commands below from the repository root, using
fresh output paths.

## Additional row definitions

```sh
sage -python -B tools/convert_endpoint.py --output /tmp/freiman-endpoint.json
```

This converts the archived discovery certificate
`old/Markov_interior/research/endpoint.json` into the current state, row and
successor format, matching `certificates/freiman_endpoint.json`.
See [numeric input regeneration](../certificates/README.md#regenerate-numeric-inputs)
for the `prepare.py` commands.

## Starting intervals and adoption array

```sh
sage -python -B tools/convert_ray.py \
  --metadata certificates/endpoint.meta.json --output /tmp/ray-v2.json \
  --alive-output /tmp/endpoint.alive.bin
```

This reads `old/Freiman/certificates/ray.json`, recomputes the current row IDs
and bins, and remaps `certificates/original.alive.bin`, adding the six named
rows. The outputs match `certificates/ray.json` and `certificates/endpoint.alive.bin`.
Omit `--alive-output` to write only the interval JSON.

The generated files still require [complete verification](../doc/VERIFICATION.md).
Past experiments remain unchanged in the [archive](../old/README.md).
