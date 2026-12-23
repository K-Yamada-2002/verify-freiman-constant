import Intervals.Input
import Intervals.Controls

/-! Execute the complete small factor of Paper.check. Both programs
decode the same tables with the same parser. -/
open Intervals
open Spectrum.Language (original extended)

def main (args : List String) : IO UInt32 := do
  try
    let certs :: work :: flags := args | throw (IO.userError "usage: paperCheck certificates work [--controls]")
    unless flags.isEmpty || flags == ["--controls"] do throw (IO.userError "unknown argument")
    let a ← Input.read original certs work "original"
    let b ← Input.read extended certs work "table"
    let f ← Input.read original certs work "endpoint"
    let paper : Paper := ⟨a,b,f⟩
    unless paper.small do
      unless paper.matchesAppendices do throw (IO.userError "row data differ from printed appendices")
      Input.check "original" a
      unless originalChain a.rows do throw (IO.userError "rejected original chain")
      Input.check "table" b
      unless extendedChains b.rows do throw (IO.userError "rejected extended chains")
      Input.check "endpoint" f
      unless rayChain (appendixA f.rows) do throw (IO.userError "rejected appendix A chain")
      throw (IO.userError "rejected 85-row chain")
    Input.summary "original" a
    Input.summary "table" b
    IO.println "below: originalChain=true extendedChains=true"
    Input.summary "endpoint" f
    IO.println "ray: rayChain=true segmentChain=true"
    IO.println "Paper.small=true"
    if flags == ["--controls"] then Controls.run paper work
    return 0
  catch e =>
    IO.eprintln s!"check error: {e}"
    return 1
