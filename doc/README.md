# Intervals in the Lagrange and Markov Spectra

Koki Yamada · Kyoto University

[PDF](out/intervals.pdf) · [LaTeX source](intervals.tex) · [Verification guide](VERIFICATION.md)

This paper will constitute the main part of the author's master's thesis
at Kyoto University.

The Git tag `arxiv-v1` marks the first submission
([`de6d65d`](https://github.com/K-Yamada-2002/verify-freiman-constant/tree/de6d65d918b28b40a90c0a94b3633bde79834efd)).
The SageMath and C++ verifier and its certificates are identical to those at
[`2dc3054bb407`](https://github.com/K-Yamada-2002/verify-freiman-constant/tree/2dc3054bb407362ef15d5402bb9f9f958645a1ae),
the commit cited in Appendix D.

## Reading guide

| Topic | Where to look |
|---|---|
| Hall's ray and the two intervals below it | Section 1, especially Theorems 1.1(i) and 1.2 |
| Continued fractions, states, T-intervals and successive coverings | Sections 2–3 |
| Realization in both spectra | Sections 4.1–4.2 |
| The full half-line and the intervals below it | Sections 4.3–4.4 and the initial intervals in Appendices A–B |
| Testing covers, searching for closed tables and verifying them | Section 5 |
| The ordinary tables and the five additional rows for Freiman's constant | Sections 6.1–6.2 |
| Noncentral bounds and verification of the initial intervals | Sections 6.3–6.4 |
| Arithmetic and reproduction of the computations | Appendices C–D, the [verification guide](VERIFICATION.md) and the [certificates](../certificates/README.md) |

Build the manuscript from the repository root with

```sh
latexmk -pdf -outdir=doc/out doc/intervals.tex
```

## Related proofs

- [Schecker's argument](../Schecker/doc/out/schecker.pdf) ([TeX](../Schecker/doc/schecker.tex), in Japanese)
  explains the calculations in the [Schecker notebooks](../Schecker/README.md).
- [Earlier proof of the Freiman half-line](../old/doc/out/lemma2_schecker.pdf)
  ([TeX](../old/doc/lemma2_schecker.tex), in Japanese) gives the analytic argument for the
  [archived Freiman verifier](../old/Freiman/README.md), which checks four
  local conditions near the endpoint. The verifier records the SHA-256 hash
  of this TeX source in its report.
- [V1 proof of the interior intervals](../old/V1/PROOF.md) accompanies the
  [archived V1 verifier](../old/V1/README.md).
- [Lean project](../Lean/README.md) documents the formal proofs and V2
  certificate checks for Theorems 1.1(i) and 1.2 in $L\cap M$.

Input examples for `prepare.py` are in [examples/](examples/).
