import Intervals.Paper
import ClosedTable.Parser

/-! In-memory negative controls. Called only after baseline acceptance.
No mutation here is written to a certificate or witness file. -/
namespace Intervals.Controls
open Berstein Berstein.GraphCertificate Berstein.GraphReplay
open Spectrum ClosedTable ClosedTable.Exact

private def reject (name : String) (ok : Bool) : IO Unit := do
  if ok then throw (IO.userError s!"accepted negative control {name}")
  IO.println s!"rejected {name}"

private def geometry {F : Language} (T : Table F) (work : System.FilePath) (name : String)
    (unit g : Nat) : IO (List Cell) := do
  let bytes ← IO.FS.readBinFile (work / "graphs" / name / "witnesses" / s!"geometry_{g}.bin")
  let cells ← match (parseWitness true unit g).run ⟨bytes,0⟩ with
    | .error e => throw (IO.userError e)
    | .ok (cells,_) => pure cells
  unless checkGeometry T.input T.alive g cells do throw (IO.userError s!"bad baseline {name}/{g}")
  return cells

private def paths (p : Paper) (work : System.FilePath) : IO Unit := do
  let T := p.originalRows.table
  let c :: cs ← geometry T work "original" unit48 0
    | throw (IO.userError "empty baseline geometry")
  reject "missing-cell" (checkGeometry T.input T.alive 0 cs)
  reject "missing-path" (checkCell T.input T.alive 0 {c with paths := c.paths.drop 1})
  let some path := c.paths.head? | throw (IO.userError "missing baseline path")
  let some i := path.vertices.head? | throw (IO.userError "missing baseline vertex")
  let v := c.vertices[i]!
  reject "empty-destinations" (checkCell T.input T.alive 0
    {c with vertices := c.vertices.set! i {v with typeMask := 0}})
  reject "invalid-destination-bin" (checkCell T.input T.alive 0
    {c with vertices := c.vertices.set! i {v with last := T.input.bins}})
  let E := p.rayRows.table
  let e :: _ ← geometry E work "endpoint" unit56 727
    | throw (IO.userError "missing endpoint row")
  for t in [32,33] do
    let some j := (List.range e.vertices.size).find? (fun k =>
      typeSelected (e.vertices[k]?.getD default).typeMask t)
      | throw (IO.userError s!"missing destination type {t}")
    let vertex := e.vertices[j]!
    let mask := vertex.typeMask &&& 0xffffffff
    reject s!"truncated-type-{t}" (checkCell E.input E.alive 727
      {e with vertices := e.vertices.set! j {vertex with typeMask := mask}})

private def labels (p : Paper) : IO Unit := do
  let T := p.originalRows.table
  let side := T.meaning 0
  let s := {side with raw := side.raw.set! 0 (ofRat 0)}
  let bad := {T with sides := T.sides.set! 0 s}
  reject "zero-tail" (bad.checkSide 0)
  let U := p.extendedRows.table
  let some i := (List.range U.input.states).find? (fun i => (U.meaning i).state.val ≥ 5)
    | throw (IO.userError "no extended suffix states")
  let wrong := {U with sides := U.sides.set! i {U.meaning i with state := 0}}
  reject "extended-suffix" (wrong.checkSide i)
  let E := p.rayRows.table
  let grid := {E with cuts := E.cuts.set! 147 0}
  reject "wrong-refined-cut" grid.checkCuts
  let reference := {E with sides := E.sides.set! 28 {E.meaning 28 with special := false}}
  reject "wrong-periodic-reference" (reference.checkSide 28)
  let tag := (E.tr 22 44).constant
  let changed := {E with constants := E.constants.set! tag (add (E.constValue tag) (ofRat 1))}
  reject "wrong-singleton-factor" (changed.checkTransition 22 44)
  let ordinary := (T.tr 0 0).constant
  let wrongFactor := {T with constants := T.constants.set! ordinary (ofRat 0)}
  reject "wrong-constant-factor" (wrongFactor.checkTransition 0 0)

private def intervals (p : Paper) : IO Unit := do
  let f := p.rayRows
  let T := f.table
  let some r := f.rows.head? | throw (IO.userError "missing first row")
  let some d := r.children.head? | throw (IO.userError "missing first child")
  let some w := d.roots.head? | throw (IO.userError "missing first type")
  let bit := ((w.leftIndex*T.input.states+w.rightIndex)*T.input.bins+w.bin)*T.input.types+w.type
  let removed := {T with alive := T.alive.set! bit 0}
  reject "freiman-adoption" (w.check removed r.center)
  let shiftedBin := {w with bin := w.bin+1}
  reject "wrong-root-bin" (shiftedBin.ratioCheck T)
  let moved := {w with lo := add w.lo (ofRat (1/10^12))}
  reject "moved-endpoint" (moved.check T r.center)
  let shortened := {r with upper := add r.entry.hi (ofRat (1/10^12))}
  reject "outward-rounding" (shortened.check T)
  let some entrance := f.rows[4]? | throw (IO.userError "missing entrance")
  let missing := {entrance with children := entrance.children.drop 1}
  reject "missing-entrance-child" (missing.cover T)
  let some b := p.extendedRows.rows[2]? | throw (IO.userError "missing fixed block")
  let core := {b.core with bound := backgroundValue .extended}
  reject "fixed-core-too-low" core.check
  let some near := f.rows[48]? | throw (IO.userError "missing boundary block")
  let boundary := {near.core with bound := backgroundValue .original}
  reject "boundary-excess-ignored" boundary.check
  let changed := {p with rayRows := {f with rows := f.rows.set 0 shortened}}
  reject "printed-row-mismatch" changed.matchesAppendices
  let rows := appendixA f.rows
  reject "gap-in-ray" (rayChain (rows.set 1 r))
  reject "gap-below-ray" (extendedChains (p.extendedRows.rows.set 8 b))

def run (p : Paper) (work : System.FilePath) : IO Unit := do
  labels p
  intervals p
  paths p work

end Intervals.Controls
