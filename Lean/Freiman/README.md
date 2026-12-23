# Earlier Markov half-line proof

See the [V2 formalization](../README.md) for the paper proofs of
$[c_F,\infty)\subseteq L\cap M$ and both intervals below Hall's ray.

The target is $[c_F,\infty)\subseteq M$, where $c_F$ is the exact quadratic Freiman
constant. `Freiman.ray_subset_markov_of_check` proves this inclusion from a
single finite executable acceptance predicate, `Freiman.rayCheck`. It assumes
no interval filling, spectral domination, or Markov membership results.

## Proof components

| Modules | Content |
|---|---|
| `Setup`, `CylinderCover`, `GraphState`, `GraphSuccessor` | Actual compact continued-fraction cylinders and infinite realizations for arbitrary fixed root words, using the existing general table |
| `Root`, `RootCover` | Actual root-word checks, exact quadratic endpoints, finite sum coverage, and the upper ray $[13/2,\infty)\subseteq M$ |
| `Markov`, `Spectral`, `FiniteRay` | Central gluing, uniform noncentral bounds, and a finite chain from the initial interval to $13/2$ |
| `Endpoint`, `LocalInvariant` | Exact endpoint $c_F$, periodic returns, recurrent shape boxes, and the `33` loop's invariant at $\zeta=(\sqrt{13}-3)/2$ |
| `Coordinate`, `LocalSide`, `LocalCheck`, `LocalSound`, `LocalGeneral`, `LocalSelf` | Sound local successor checks, actual word extensions, and interval conversion between the $S$ and $V_\zeta$ coordinates |
| `LocalCover`, `Initial` | One combined local/general infinite construction, realizing the closed interval starting exactly at `c_F` |
| `Main` | Joins the initial interval, finite chain, and upper ray into $[c_F,\infty)\subseteq M$ |

## Rechecking the earlier proof

Run `lake build Freiman` and `lake env lean Freiman/Audit.lean` in
`Lean/` to check the mathematical sources and display their logical
dependencies. Commit `de6d65d` (local tag `lean-v1`) preserves the V1
replay drivers, input paths and instructions. The current verification
uses the V2 endpoint table and includes the Lagrange argument.
