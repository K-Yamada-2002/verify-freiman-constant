# Verify Freiman Constant

We verify that the half-line starting at Freiman's constant lies in both the
Markov and Lagrange spectra, then use the same covering method to construct
intervals of positive length in both spectra below that constant.

## Intervals below Hall's ray

We prove that two closed intervals strictly below Freiman's constant lie in
both the Markov and Lagrange spectra:

```math
[4.51104888,\,4.52]\;\cup\;[4.52173315,\,4.52762938]\;\subseteq\; M\cap L.
```

The second interval extends the original $[4.52578,4.52754]$ at both ends.
The verifier checks all three inclusions with exact rational endpoints.
The interiors of the two displayed intervals therefore give explicit open
sets in both spectra below Hall's ray. [Proof](Markov_interior/old/PROOF.md)
and [reproduction instructions](Markov_interior/old/README.md).

## The Freiman half-line and Lean verification

We also prove $[c_F,\infty)\subseteq M\cap L$ by combining exact finite
certificates with an infinite continued-fraction argument. Optimality of
the endpoint is outside the scope of this construction. [Proof and verifier](Freiman/README.md).

Lean proves checker soundness for two Markov-spectrum inclusions. Compiled
execution of the checkers verifies the concrete certificates for each:

- $[4.52578,4.52754]\subseteq M\cap(-\infty,c_F)$, the original interior interval. [Lean proof and replay](Lean/Berstein/README.md).
- $[c_F,\infty)\subseteq M$, the complete Freiman half-line. [Lean proof and replay](Lean/Freiman/README.md).

## Code: start here

From the repository root:

```sh
# Complete interior-interval verification.
sage -python -B Markov_interior/old/verify.py

# Complete Freiman-ray verification, including the full finite table.
python3 -B -S Freiman/verify.py
```

### The complete interior-interval proof

[Markov_interior/](Markov_interior/README.md) contains the V2 verifier and its
proof certificates. From the repository root, run:

```sh
sage -python -B Markov_interior/verify.py --output /tmp/markov-v2-verified.json
```

It needs SageMath and a C++17 compiler. It regenerates the inputs, replays both
fixed adoption arrays, and checks all three Markov/Lagrange interval claims.

| Source | Responsibility |
|---|---|
| [prepare.py](Markov_interior/prepare.py) | V2 numeric input and metadata generation |
| [verify.py](Markov_interior/verify.py) | End-to-end verification of the three interval claims |
| [verify_intervals.py](Markov_interior/verify_intervals.py) | Root coverage, noncentral bounds, exact interval endpoints, and Lagrange gluing conditions |
| [kernel.cpp](Markov_interior/kernel.cpp) | Fixed-family replay by uniform child coverage; V2 search is unfinished |
| [interval.hpp](Markov_interior/interval.hpp) | Outward interval arithmetic with private integer representation |

The infinite arguments are in [PROOF.md](Markov_interior/old/PROOF.md), and all
required inputs are in [certificates/](Markov_interior/certificates/README.md).
The default verifier checks both full tables, all 64 starting records,
uniform noncentral bounds, and all three interval inclusions.
`--tables-only` is the explicit narrower mode and emits no interval claim.
The unchanged [old/](Markov_interior/old/README.md) snapshot preserves the
complete V1 implementation, including deletion search and optional independent
audits. It can be copied elsewhere and run with `sage -python -B verify.py`.
The [V2 format guide](Markov_interior/FORMAT.md) explains the current records
with examples and a V1 comparison. The archived
[V1 format guide](Markov_interior/old/FORMAT.md) documents the original layout.

### The complete Freiman-ray proof

[Freiman/](Freiman/README.md) contains the compact implementation and fixed
certificates; its mathematical proof is in the root [doc/](doc/README.md).
To run elsewhere, copy both `Freiman/` and `doc/` under one parent, then run
`python3 -B -S verify.py` inside `Freiman/`. The verifier also hashes the TeX paper.

| Source | Responsibility |
|---|---|
| [verify.py](Freiman/verify.py) | Default end-to-end verification of the ray |
| [proof.py](Freiman/proof.py) | Four local endpoint conditions, entry covers, all-position bounds, and the ray chains |
| [prepare.py](Freiman/prepare.py) | Exact continued-fraction arithmetic and numeric input generation |
| [kernel.cpp](Freiman/kernel.cpp) | Deletion search and fixed-table replay |
| [audit.py](Freiman/audit.py) | Independent input semantics, checked every run |
| [audit.cpp](Freiman/audit.cpp) | Optional separate exhaustive coverage implementation |

The fixed inputs are the four files in
[certificates/](Freiman/certificates/README.md). The original general table and
ray certificate bytes are preserved. The finite row universe is 4,801,280
parameter-box conditions, of which 3,464,816 are adopted.
[TABLE_FORMAT.md](Freiman/TABLE_FORMAT.md) explains the input and adoption array.

```sh
# Full ray proof, additionally checking every row with the separate C++ implementation.
python3 -B -S Freiman/verify.py --independent --output /tmp/freiman-proof.json

# Only the general table, including exact input regeneration; no ray claim.
python3 -B -S Freiman/verify.py --table-only
```

The whole-ray proof also checks 186 local successors, 379 successors for
34 entry covers, 136 initial bands and 91 noncentral-bound cases.
The infinite iteration, Markov realization and Lagrange gluing are in
the [paper](doc/out/lemma2_schecker.pdf), with the code correspondence in Appendix A.
Builds and intermediate reports use a temporary directory; cached success flags
are not proof inputs. The current directory has no `src/`, role subpackages,
launcher, historical experiments, or generated executables.

To search the finite universe, compile [kernel.cpp](Freiman/kernel.cpp) and omit
the adoption array. See the [commands and scope](Freiman/README.md#入力と探索).
Historical root/menu discovery, protected-seed expansion, and earlier files are
retained in Git commit `2ac2b5e20dedd8255954c5a32f5694649defd771`. They are not
dependencies of either current analytic proof and are omitted from the current tree.

### Interval proof versus table closure

The original [interval proof](Markov_interior/old/PROOF.md) contains both parts.
Closed covers realize every point of admitted initial bands by actual infinite
continued fractions. The root and noncentral checks make the central value the
supremum at all positions, proving Markov membership. Periodic-block gluing and
the checked positive margins give Lagrange membership. All are part of the
original `Markov_interior/old/verify.py` result.

The [Lean interior-interval proof](Lean/Berstein/README.md) concerns the original
3,464,816-row table and original interval. The extended table and endpoints have
not been added to that formalization. A failed bounded search does not establish
nonexistence.

## Introduction

For an irrational number $\alpha$, define

```math
\ell(\alpha)= \limsup_{q\to\infty}\frac{1}{q\|q\alpha\|},
```

where $\|x\|$ denotes the distance from $x$ to the nearest integer.

The Lagrange spectrum is

```math
L = \{\ell(\alpha) < \infty: \alpha\in\mathbb{R}\setminus\mathbb{Q}\}.
```

Hall [^hall] proved that $L$ contains a half-line extending to infinity, now called Hall's ray. Freiman [^freiman] later showed that the initial point of this ray is

```math
c_F = [4;4,3,2,2,\overline{3,1,3,1,2,1}] + [0;3,2,1,1,\overline{3,1,3,1,2,1}] = \frac{2221564096 + 283748\sqrt{462}}{491993569} \approx 4.52782956616087914088\ldots,
```

now known as Freiman's constant.

For a bi-infinite sequence $a\in\mathbb Z_{>0}^{\mathbb Z}$, write

```math
\lambda_n(a)=[a_n;a_{n+1},a_{n+2},\ldots]+[0;a_{n-1},a_{n-2},\ldots],\qquad
M=\left\{\sup_{n\in\mathbb Z}\lambda_n(a)<\infty:
 a\in\mathbb Z_{>0}^{\mathbb Z}\right\}.
```

## Repository map

| Directory | Contents |
|---|---|
| [doc/](doc/README.md) | Detailed proof of the Freiman ray and a draft on intervals in the Markov spectrum |
| [Freiman/](Freiman/README.md) | Schecker-style computer-assisted proof of $[c_F,\infty)\subset M\cap L$, with exact certificates and reproduction instructions |
| [Markov_interior/](Markov_interior/README.md) | Complete interval proof, including both tables, root coverage and noncentral bounds |
| [Lean/](Lean/README.md) | Checker soundness and certificate replay for the original interior interval and the Freiman half-line in $M$ |
| [Schecker/](Schecker/README.md) | SageMath discovery notebooks and investigation of classical successor lists |
| [misc/](misc/README.md) | Supporting numerical calculations for classical proofs |

The English READMEs explain the results, evidence, and reproduction steps.
Detailed Freiman notes and the original TeX/audit expositions are in Japanese.

## Classical discovery notebooks

The following notebooks use [SageMath](https://www.sagemath.org/).

### `Schecker/`

Notebooks implementing and extending the method of Schecker [^schecker], who proved that $[\sqrt{21},\infty)\subset L$.
The first two notebooks are discussed in the [Japanese note on Schecker's proof](Schecker/doc/out/schecker.pdf).

- [schecker_proof_1.ipynb](Schecker/schecker_proof_1.ipynb) — Core search for admissible bilateral continued-fraction intervals.
  - Represents words as $A=(a_{-h},\ldots,a_{-1}\mid a_0,a_1,\ldots,a_k)$ and tests Schecker's admissibility condition (*zulässig*) via the $T$-ratio.
  - For each admissible pair, computes the corresponding $T$-interval, the maximum Lagrange values, and the resulting candidate subinterval of the Lagrange spectrum.
  - Exhaustively enumerates such pairs up to a chosen depth and merges overlapping intervals.
  - Includes saved runs for depths 7 through 11. At depth 11 the search produced two merged components, with approximate endpoints $[4.582576,6.655698]$ and $[6.655711,6.656737]$.

- [schecker_proof_2.ipynb](Schecker/schecker_proof_2.ipynb) — Investigation of Lemma 2 from Schecker's paper and of the auxiliary lemmas (*Hilfssätze*) used in its proof.
  - Tests the proposed successor lists and their admissibility and connectivity ranges.
  - Records problems in the stated successor lists and auxiliary formulae.
  
- [schecker_proof_3.ipynb](Schecker/schecker_proof_3.ipynb) — Direct automated search for short admissible 3-successors covering a given T-interval.
  - Computes T-intervals, T-ratios, and all admissibility conditions directly from the definitions, without relying on Lemma 2 or Hilfssatz 4.
  - Enumerates successors in increasing total suffix length and finds a minimum-cardinality interval cover at the first successful depth.
  - Supports exhaustive finite surveys of all admissible base intervals with bounded total depth, grouped by parity, observed T-ratio range, and successor-cover type.
  - Uses high-precision numerical arithmetic for discovery; proof candidates still require exact or interval-arithmetic certification.

### `misc/`

Supporting calculations for classical proofs.

- [hall_proof.ipynb](misc/hall_proof.ipynb) — Numerical checks of inequalities used in Hall's proof [^hall].
  - For each of the three interval types, computes lower bounds on the ratios $|M_1|/|I|$ and $|M_2|/|I|$ that appear as lemmas in the argument that certain sums of continued-fraction Cantor sets cover an interval.

- [freiman_judin_proof.ipynb](misc/freiman_judin_proof.ipynb) — Numerical checks of inequalities used in the proof of Freiman and Judin [^freiman-judin].
  - Implements a function `ratio_of_intervals` that bounds $|A|/|B|$ when $A$ and $B$ are continued-fraction intervals sharing a common prefix.
  - Applies it to the type-1 and type-2 interval decompositions and verifies that each removed subinterval is shorter than the remaining interval.

## References

[^hall]: Hall, M. (1947). On the sum and product of continued fractions. *Annals of Mathematics*, 48(4), 966–993.

[^freiman]: Freiman, G. A. (1975). *Diophantine Approximations and the Geometry of Numbers (Markov's Problem)*. Kalinin State University Press. In Russian.

[^freiman-judin]: Freiman, G. A., & Judin, A. A. (1966). On the Markov spectrum (Russian). *Litovsk. Mat. Sb.*, 6, 443–447.

[^schecker]: Schecker, H. (1977). Über die Menge der Zahlen, die als Minima quadratischer Formen auftreten. *Journal of Number Theory*, 9(2), 121–141.
