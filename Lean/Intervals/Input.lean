import Intervals.Row
import ClosedTable.Labels

/-! Text decoder for initial intervals, entrance children and root bands. -/
namespace Intervals.Input
open Berstein.GraphReplay ClosedTable ClosedTable.Labels Spectrum

def entry (F : Language) : TextParser (Entry F) := do
  return ⟨← word,← word,← rational,← rational,← number F,← number F⟩

def direct (F : Language) : TextParser (Direct F) := do
  let e ← entry F
  let count ← natural
  let roots ← (List.range count).mapM fun _ => do
    return (⟨e.left,e.right,← natural,← natural,← natural,← natural,
      ← number F,← number F⟩ : Root F)
  return ⟨e,roots⟩

def row (F : Language) (id : Nat) : TextParser (Row F) := do
  unless (← natural) = id do throw "incorrect row ID"
  let e ← entry F
  let core : Spectrum.Certificate F := ⟨← word,← word,← digit,← state,← state,← number F⟩
  let upper ← number F
  let count ← natural
  let children ← (List.range count).mapM fun _ => direct F
  return ⟨e,children,core,upper⟩

def rows (F : Language) : TextParser (List (Row F)) := do
  unless (← token) = "ROWS_V2" && (← natural) = radicand F do throw "bad row header"
  let n ← natural
  (List.range n).mapM fun i => row F (i+1)

def read (F : Language) (certs work : System.FilePath) (name : String) : IO (Family F) := do
  let T ← Labels.read F certs work name
  let rs ← readText (rows F) (work / (name ++ ".rows"))
  return ⟨T,rs⟩

def check {F : Language} (name : String) (f : Family F) : IO Unit := do
  let T := f.table
  Labels.check name T
  unless f.rowsCheck do
    for (r,i) in f.rows.zipIdx 1 do
      unless r.check T do
        if !r.entry.check r.center then throw (IO.userError s!"{name}: row {i} endpoints")
        if !r.core.check then throw (IO.userError s!"{name}: row {i} noncentral bound")
        for (d,j) in r.children.zipIdx 1 do
          unless d.check T r.center r.entry do
            for w in d.roots do
              unless w.check T r.center do
                throw (IO.userError s!"{name}: row {i}, child {j}, type {w.type} rejected")
            throw (IO.userError s!"{name}: row {i}, child {j} cover")
        throw (IO.userError s!"{name}: row {i} rejected")
    throw (IO.userError s!"{name}: initial intervals rejected")

def summary {F : Language} (name : String) (f : Family F) : IO Unit := do
  let T := f.table
  IO.println s!"{name}: semanticCheck=true states={T.input.states} bins={T.input.bins} types={T.input.types} cuts={T.cuts.size}"
  let directRows := f.rows.flatMap (·.children)
  let bands := (directRows.map (fun d => d.roots.length)).sum
  IO.println s!"{name}: rowsCheck=true intervals={f.rows.length} direct={directRows.length} adopted_bands={bands}"

end Intervals.Input
