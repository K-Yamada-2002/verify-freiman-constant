import ClosedTable.Parser

/-! Numeric part of the V2 acceptance predicate. Each invocation rechecks
the prepared differences and all adopted cells in the specified range. -/

open Berstein.GraphReplay Berstein.GraphCertificate

def main (args : List String) : IO UInt32 := do
  try
    if args.length != 3 && args.length != 5 then
      IO.eprintln "usage: paperReplay input.dat alive.bin witnesses_folder [geometry_begin geometry_end]"
      return 2
    let (unit,input,alive) ← readTable (args[0]!) (args[1]!)
    if !(input.sides.all checkPrepared) then throw (IO.userError "unverified difference bounds")
    let begin := if args.length = 5 then (args[3]!).toNat?.getD (input.states*input.states) else 0
    let finish := if args.length = 5 then (args[4]!).toNat?.getD 0 else input.states*input.states
    if !(begin < finish && finish ≤ input.states*input.states) then throw (IO.userError "invalid geometry range")
    let started ← IO.monoMsNow
    let mut rowCount := 0
    let mut cellCount := 0
    let mut vertexCount := 0
    let mut pathNodes := 0
    for geometry in [begin:finish] do
      let bytes ← IO.FS.readBinFile s!"{args[2]!}/geometry_{geometry}.bin"
      let cells ← match parseWitness true unit geometry |>.run ⟨bytes,0⟩ with
        | .error e => throw (IO.userError s!"geometry {geometry}: {e}")
        | .ok (cells,_) => pure cells
      if !(checkGeometry input alive geometry cells) then
        for cell in cells do
          if !(checkCell input alive geometry cell) then
            throw (IO.userError s!"rejected geometry={geometry} bin={cell.bin}")
        throw (IO.userError s!"missing/extra cell in geometry {geometry}")
      for cell in cells do
        cellCount := cellCount+1
        vertexCount := vertexCount+cell.vertices.size
        rowCount := rowCount+cell.paths.length
        pathNodes := pathNodes+(cell.paths.map (·.vertices.length)).sum
      let elapsed := (← IO.monoMsNow)-started
      IO.println s!"geometry={geometry} rows={rowCount} cells={cellCount} selected_vertices={vertexCount} path_nodes={pathNodes} elapsed_ms={elapsed}"
    IO.println s!"accepted geometries=[{begin},{finish}) adopted_rows={rowCount} adopted_cells={cellCount}"
    return 0
  catch e =>
    IO.eprintln s!"replay error: {e}"
    return 1
