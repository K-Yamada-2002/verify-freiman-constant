import ClosedTable.Parser
import ClosedTable.Check

/-! Decoder for untrusted exact labels. All semantic obligations are
verified by `Table.semanticCheck` on the decoded data. -/
namespace ClosedTable.Labels
open Berstein Berstein.GraphReplay HallRay.ContinuedFraction Spectrum

def rational : TextParser ℚ := do
  let a ← integer
  let b ← natural
  if b = 0 then throw "zero denominator"
  return (a : ℚ) / b

def number (F : Language) : TextParser (Number F) := do
  return ⟨⟨← rational,← rational⟩,⟨← rational,← rational⟩⟩

def digit : TextParser PartialQuotient := do
  let d ← natural
  if h : 0 < d then return ⟨d,h⟩
  else throw "zero partial quotient"

def word : TextParser Word := do
  let n ← natural
  (List.range n).mapM (fun _ => digit)

def state : TextParser State := do
  let s ← natural
  if h : s < 9 then return ⟨s,h⟩
  else throw "invalid suffix state"

def parse (F : Language) (input : GraphCertificate.Input) (alive : ByteArray) :
    TextParser (Table F) := do
  unless (← token) = "EXACT_V2" && (← natural) = radicand F do throw "bad label header"
  let mut extensions := #[]
  for _ in [:input.extensions] do extensions := extensions.push (← word)
  let mut cuts := #[]
  for _ in [:input.bins+1] do cuts := cuts.push (← rational)
  let mut representatives : Array (Nat × Nat) := #[]
  let n ← natural
  for _ in [:n] do representatives := representatives.push (← natural,← natural)
  let mut sides := #[]
  for s in input.sides do
    let st ← state
    let shape : QBounds := ⟨← rational,← rational⟩
    let special ← flag
    let mut raw := #[]
    for _ in [:s.tails.size] do raw := raw.push (← number F)
    sides := sides.push ⟨st,shape,special,raw⟩
  let T : Table F := ⟨input,alive,sides,extensions,cuts,#[]⟩
  -- Treat a pair of indices as a proposed exact value, then require the
  -- checker to confirm it at every occurrence of that constant tag.
  let constants := representatives.map fun (i,e) =>
    let j := (T.tr i e).state.toNat
    (derivativeAt ((T.word e).map Subtype.val) (T.ref i) (T.ref j)
      (T.meaning i).shape.lo).getD default
  return {T with constants}

def read (F : Language) (certs work : System.FilePath) (name : String) : IO (Table F) := do
  let (_,input,alive) ← readTable (certs / (name ++ ".dat")) (certs / (name ++ ".alive.bin"))
  readText (parse F input alive) (work / (name ++ ".labels"))

def check {F : Language} (name : String) (T : Table F) : IO Unit := do
  unless T.semanticCheck do
    if !T.dimensions then throw (IO.userError s!"{name}: wrong dimensions")
    if !T.checkCuts then throw (IO.userError s!"{name}: rejected cuts")
    for i in [:T.input.states] do
      unless T.checkSide i do
        for e in [:T.input.extensions] do
          unless T.checkTransition i e do
            throw (IO.userError s!"{name}: rejected side {i}, extension {e}")
        throw (IO.userError s!"{name}: rejected side {i}")
    throw (IO.userError s!"{name}: rejected table")
  IO.println s!"{name}: semanticCheck=true states={T.input.states} extensions={T.input.extensions} cuts={T.cuts.size}"

end ClosedTable.Labels
