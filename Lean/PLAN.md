# Proof architecture for intervals.tex

The [main theorem](Intervals/Paper.lean) combines two finite tests.
The small test includes all word, number, row and initial interval
checks. The replay test covers every adopted row of each graph.
`Paper.assemble` joins the tests for the same table.

## The mathematical argument

| Paper | Lean source | Result |
|---|---|---|
| §1 | [Basic](Spectrum/Basic.lean), [Markov](Berstein/Markov.lean) | Finite Perron limsup and supremum on sequences of positive integers |
| §§2–3 | [Cylinders](ClosedTable/Cylinders.lean), [ClosedCover](Berstein/ClosedCover.lean) | Nested compact cylinders with shrinking hulls realize each point in the target |
| §4.1 | [Center](Spectrum/Center.lean), [Noncentral](Spectrum/Noncentral.lean) | Every checked completion has a maximum at the center when its value is at least the threshold |
| §4.2 | [Blocks](Spectrum/Blocks.lean), [Lagrange](Spectrum/Lagrange.lean) | Spaced copies of growing central blocks give a sequence with the required limsup |
| §4.3 | [Endpoint](Intervals/Endpoint.lean) | The first pair of extrema realizes the exact radical $c_F$ |
| §4.3 | [Center](Spectrum/Center.lean), [Main](Intervals/Main.lean) | Raising the central digit by a nonnegative integer preserves dominance and fills the ray |
| §§5.1–5.2 | [Language](Spectrum/Language.lean), [Bounds](Spectrum/Bounds.lean), [Greedy](Spectrum/Greedy.lean), [Extrema](ClosedTable/Extrema.lean) | All legal tails lie between the checked endpoints, and both extrema are attained |
| §5 | [Geometry](ClosedTable/Geometry.lean), [Transport](ClosedTable/Transport.lean), [Side](ClosedTable/Side.lean) | Shape and derivative estimates hold throughout each real box |
| §§5–6.2 | [Check](ClosedTable/Check.lean), [Facts](ClosedTable/Facts.lean), [Successor](ClosedTable/Successor.lean) | Each covered point has a successor with compatible actual prefixes and adopted destination |
| §6.3 | [Background](Spectrum/Background.lean), [Maximum](Spectrum/Maximum.lean), [Boundary](Spectrum/Boundary.lean) | Exact background maxima and the error bound for every tail position |
| §6.4 | [Root](ClosedTable/Root.lean), [Row](Intervals/Row.lean) | The relative interval $J$ is filled and every completion has the required noncentral bound |
| Appendices A and B | [Printed](Intervals/Printed.lean), [Local](Intervals/Local.lean) | Kernel proofs of all overlaps, inward roundings and noncentral bounds |
| Theorems 1.1(i), 1.2 | [Reduction](Intervals/Reduction.lean), [Paper](Intervals/Paper.lean) | The sums checked for 54 and 24 specified rows give both inclusions |

The background calculation fixes four consecutive digits starting at
the position of interest. They determine the state for the inward
tail in reverse order and the state for the outward remainder in forward
order. This gives 81 cases for each language. `Spectrum.Maximum.attained`
constructs maximizing sequences with the block 31312. Kernel evaluation
checks the finite identities for both maxima.
[BoundaryRanges](Spectrum/BoundaryRanges.lean) verifies bounds on the
reverse histories for all 81 words at every suffix state. This lets
each row check just the two endpoints at the core boundary.

For the table argument the graph index records a suffix state, parity
and a rational enclosure of the denominator ratio. A real state also
keeps the two entire prefixes. Positive progress on at least one side,
continuant growth and the scale ratio bounds force both cylinders to
shrink. Compactness then gives two actual infinite tails.

The original and extended languages use $\sqrt{462}$ and $\sqrt{41667}$,
respectively. The last four endpoint states normalize at
$\zeta=(\sqrt{13}-3)/2$. [Arithmetic](ClosedTable/Arithmetic.lean) checks
nested quadratic expressions, including mixed derivatives. The exact
reference for the derivative is independent of the physical endpoints.
A shared constant tag needs equality of exact values. Constancy follows
from the cross-product identity or a singleton shape interval.

## The executable checks

1. [paper_labels.py](scripts/paper_labels.py) proposes automaton states,
   exact endpoint labels, reference choices, rational cuts and representatives
   for derivative tags. [Labels](ClosedTable/Labels.lean) decodes them.
   `Table.semanticCheck` validates them against the decoded numeric table.
2. [paper_rows.py](scripts/paper_rows.py) reads the two appendices and
   [the certificates](../certificates/README.md). It checks row IDs,
   outward words, centers and relative bands. [Input](Intervals/Input.lean)
   reads exact algebraic proposals. Each direct band must match an
   adopted type. Entrance children must be legal prefix extensions
   and cover the whole parent. The rational inward rounding is checked
   after this coverage step. The endpoint $c_F$ stays exact.
   `Paper.matchesAppendices` also compares every decoded row selected
   by the paper with the independent Lean constants in `Printed`.
3. [paperCheck](Intervals/Replay.lean) evaluates `Paper.small`. It checks
   both languages, 109 initial intervals and the overlap chains. Appendix A
   alone reaches $5.528909437>c_F+1$. Appendix B uses 4.5252 to join its
   first two groups. Its third group covers $I_2$.
4. [export_graph.cpp](scripts/export_graph.cpp) proposes paths. The
   [replay executable](ClosedTable/Replay.lean) checks the prepared
   differences and runs `GraphCertificate.checkGeometry` on each state pair.
   [GraphCertificate](Berstein/GraphCertificate.lean) and its
   [consequences](Berstein/GraphCertificateFacts.lean) verify exact
   coefficient identities, interval comparisons, destination masks and
   image bins. The 56-bit table uses a 64-bit destination mask.
5. [Controls](Intervals/Controls.lean) tests 22 in-memory corruptions.
   [verify.py](scripts/verify.py) checks that every expected rejection is
   recorded. It revalidates ranges and exact per-geometry counts against the
   Boolean adoption arrays and records the hashes needed for a repeat run.

See the [verification guide](README.md#verify-the-v2-distribution) for
the full and development commands. A successful quick run does not certify
closure of the three tables.
