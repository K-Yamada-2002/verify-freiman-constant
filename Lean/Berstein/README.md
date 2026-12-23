# Original interior-interval proof

[`Berstein.target_interval_subset`](Main.lean) proves the conditional
inclusion $[4.52578,4.52754]\subseteq M\cap(-\infty,c_F)$ from the
original checker. The midpoint 4.52666 is an interior point. The
[paper formalization](../README.md) covers this interval in both spectra
and uses the V2 tables.

The earlier proof uses the outward words 322 and 431, the central digit
4 and the language avoiding 31313. Appended digits belong to 1, 2, 3.
The original proof and its theorem names remain available here.
Run `lake build Berstein` and `lake env lean Audit.lean` from `Lean/`
to check the proof sources and list the axioms.

## How the proof fits together

| Stage | Main modules and obligations |
|---|---|
| Real-number semantics | `Markov`, `Forbidden31313` and `CFInvariant` define bi-infinite continued fractions and bound infinite tails with a five-state automaton. |
| Input validation | `Quadratic462`, `QuadraticCF`, `SemanticCheck` and `SemanticSound` check exact endpoint identities, words, states, parity and constant tags. |
| Uniform bounds over boxes | `Normalization`, `FractionalLinear`, `ClosedTable.Geometry`, `SemanticTransport` and `GraphNumericSound` bound normalized differences, shape ratios and derivative multipliers. |
| Finite-table coverage | `GraphCertificate` and `GraphCertificateFacts` check interval chains, adopted destinations and coverage by ratio boxes. |
| Passage to infinite sequences | `ActualCylinders`, `CylinderCover`, `GraphState` and `GraphSuccessor` prove realization by nested compact cylinders that shrink on both sides. |
| Initial interval | `RootFacts`, `RootCheck` and `RootState` use the prefixes 322 and 431 and the 25 initial bands. |
| Central dominance | `SpectralVerified` bounds every noncentral position by $4525423/1000000$ for every legal tail. The kernel evaluates 4,372 finite checks. |
| Main result | `CertificateCheck`, `Verified` and `Main` derive interval membership and interior points from certificate acceptance. |

The noncentral bound combines finite checks near the core with six inward
digits and automaton bounds for distant positions. The original informal
replacement argument is not imported as an unproved premise.

Constant tags are checked by exact quadratic-field identities. At ratio
boundaries, the proof establishes that a verified box can be chosen even
when only one of the touching boxes is adopted. Finite graph closure is connected to actual shrinking
continued-fraction cylinders before interval filling is concluded.

## Earlier verification record

Commit `de6d65d` (local tag `lean-v1`) contains the V1 drivers, original
certificate paths and the previous `Lean/verification-baseline.json`.
That run covered 3,464,816 adopted rows. The current V2 `original` table
has 3,437,696 adopted rows. Use the [current instructions](../README.md)
to reproduce the V2 verification.
