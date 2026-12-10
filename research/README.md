# Certificate generation and conversion

These tools reproduce the saved Freiman definitions, interval rows and
adoption array. They run with SageMath and import the current root code.
Normal verification reads `certificates/` and does not import these tools.

From the repository root, use fresh output paths:

```sh
sage -python -B research/convert_endpoint.py --output /tmp/freiman-endpoint.json
sage -python -B prepare.py --forbidden 31313 --macro --lower-tail-depth 6 \
  --low -155 --high 154 --bits 56 --states /tmp/freiman-endpoint.json \
  --output /tmp/freiman-endpoint
sage -python -B research/convert_ray.py \
  --metadata /tmp/freiman-endpoint.meta.json --output /tmp/ray-v2.json \
  --alive-output /tmp/fixed.alive.bin
sage -python -B verify.py --endpoint /tmp/freiman-endpoint \
  --alive /tmp/fixed.alive.bin --ray /tmp/ray-v2.json
```

`convert_endpoint.py` reads the unchanged discovery certificate in
`old/Markov_interior/research/endpoint.json`. `convert_ray.py` reads the old
ray in `old/Freiman/certificates/ray.json` and remaps the current saved
`certificates/original.alive.bin`, adding the six named rows.
The generated adoption array still requires fixed-table replay.

Past discovery scripts, prototype generators, patches and experiment results
remain unchanged in [old/Markov_interior/research](../old/Markov_interior/research/README.md).
See [certificates/README.md](../certificates/README.md) for data formats and counts.
