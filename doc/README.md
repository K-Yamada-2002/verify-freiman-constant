# Papers

## English manuscript

**Intervals in the Lagrange and Markov Spectra** — preliminary draft, December 12, 2026

[PDF](out/intervals.pdf) · [LaTeX source](intervals.tex)

Sections 2–5 develop the covering argument. Section 6 extends the verified
segment $[c_F,6]$ to the full half-line by increasing the central digit.
Section 7 treats the two intervals below Hall's ray. For the finite calculations,
read Section 8 alongside the [verification guide](VERIFICATION.md) and
[certificate descriptions](../certificates/README.md).

Build the draft from the repository root with

```sh
latexmk -pdf -outdir=doc/out doc/intervals.tex
```

## Japanese notes

| Paper | TeX | PDF |
|---|---|---|
| Intervals in the Markov spectrum (draft) | [paper.tex](paper.tex) | [paper.pdf](out/paper.pdf) |
| Proof of the Freiman half-line using Schecker's method | [lemma2_schecker.tex](lemma2_schecker.tex) | [lemma2_schecker.pdf](out/lemma2_schecker.pdf) |

`paper.tex` is a draft on the common successor-covering framework. The sections
on locally admissible interval covers and interior points below Hall's ray
are still in progress. `lemma2_schecker.tex` gives the detailed Freiman half-line
proof, with the implementation correspondence in Appendix A.
Compilation outputs are stored in `out/`.

## Related documentation

For code, certificates and execution instructions, see the
[current verification guide](VERIFICATION.md) and the
[archived Freiman verifier](../old/Freiman/README.md).
Formal verification is documented in [Lean/](../Lean/README.md).
An earlier argument for the extended interior intervals is in
[old/V1/PROOF.md](../old/V1/PROOF.md).

Input examples for `prepare.py` are in [examples/](examples/).
