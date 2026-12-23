import Berstein.GraphCertificate
import Berstein.GraphCertificateFacts
/-!
Executable replay of untrusted compact graph witnesses against the immutable
input and adoption bitmap. No subprocess result enters any mathematical check.
-/
namespace Berstein.GraphReplay
open GraphCertificate

def unit48 : Nat := 2^48
def unit56 : Nat := 2^56

structure Tokens where
  words : Array String
  pos : Nat := 0
abbrev TextParser := StateT Tokens (Except String)

def token : TextParser String := do
  let s ← get
  let some word := s.words[s.pos]? | throw s!"missing token {s.pos}"
  set {s with pos := s.pos+1}
  pure word

def integer : TextParser Int := do
  let t ← token
  let some v := t.toInt? | throw s!"invalid integer {t}"
  pure v

def natural : TextParser Nat := do
  let v ← integer
  if v < 0 then throw s!"negative natural {v}"
  pure v.toNat

def boundsFor (dyadicUnit : Nat) : TextParser QBounds := do
  let lo ← integer
  let hi ← integer
  if hi < lo then throw "reversed interval"
  pure ⟨(lo : ℚ)/dyadicUnit,(hi : ℚ)/dyadicUnit⟩

def flag : TextParser Bool := do
  match ← natural with
  | 0 => pure false
  | 1 => pure true
  | _ => throw "invalid Boolean flag"

def bounds := boundsFor unit48

def parseGraph (v2 : Bool) : TextParser (Nat × Input) := do
  let tag ← token
  let unit ← match v2,tag with
    | false,"FREIMAN_DYADIC_GRAPH_V1" | true,"FREIMAN_DYADIC_GRAPH_V2" => pure unit48
    | true,"FREIMAN_DYADIC_GRAPH_V2_D56" => pure unit56
    | _,_ => throw "invalid input magic"
  let bounds := boundsFor unit
  let states ← natural
  let extensions ← natural
  let firstExponent ← integer
  let lastExponent ← integer
  let types ← natural
  let pairCount ← natural
  let root ← if v2 then pure 0 else natural
  if states = 0 || extensions = 0 || types = 0 || types > (if v2 then 64 else 32) || lastExponent < firstExponent then
    throw "invalid dimensions"
  let bins := (lastExponent-firstExponent+1).toNat
  let mut bands := #[]
  for _ in [:types] do
    let b ← bounds
    if !(0 ≤ b.lo && b.lo < b.hi && b.hi ≤ 1) then throw "invalid band"
    bands := bands.push b
  let mut pairs := #[]
  for _ in [:pairCount] do
    let left ← natural
    let right ← natural
    let spine ← flag
    if left ≥ extensions || right ≥ extensions || (left = 0 && right = 0) then throw "invalid pair"
    pairs := pairs.push ⟨left,right,spine⟩
  let mut grid := #[]
  for _ in [:bins+1] do
    grid := grid.push (← bounds)
  if (grid[0]?.getD default).lo ≤ 0 then throw "nonpositive grid"
  for k in [:bins] do
    if !((grid[k]?.getD default).hi < (grid[k+1]?.getD default).lo) then throw "unordered grid"
  let mut sides := #[]
  for state in [:states] do
    let width ← bounds
    if width.lo ≤ 0 then throw "nonpositive width"
    let parity ← flag
    let shape ← bounds
    if shape.lo < 0 then throw "negative shape"
    let anchor ← natural
    let count ← natural
    if count = 0 || anchor ≥ count then throw "invalid anchor"
    let mut tails := #[]
    for _ in [:count] do
      tails := tails.push (← bounds)
    let mut transitions := #[]
    for _ in [:extensions] do
      let child ← integer
      if child = -1 then transitions := transitions.push ⟨-1,false,0,default,0,0⟩
      else
        if child < 0 || child ≥ states then throw "invalid child state"
        let spine ← flag
        let constant ← natural
        let derivative ← bounds
        if derivative.lo ≤ 0 then throw "nonpositive derivative"
        unless v2 do
          let _ ← bounds
          let _ ← bounds
        let lowerId ← natural
        let upperId ← natural
        if lowerId ≥ count || upperId ≥ count then throw "invalid raw endpoint"
        transitions := transitions.push ⟨child,spine,constant,derivative,lowerId,upperId⟩
    let empty := transitions[0]?.getD default
    if empty.state != (state : Int) || (!v2 && empty.lowerId != anchor) then throw "empty transition mismatch"
    let raw : Side := ⟨parity,shape,anchor,tails,transitions,#[],#[]⟩
    let some side := prepareSide raw | throw "failed side arithmetic"
    if !checkPrepared side then throw "invalid prepared arithmetic cache"
    sides := sides.push side
  let s ← get
  if s.pos != s.words.size then throw "extra input token"
  pure (unit,⟨states,extensions,bins,types,firstExponent,root,bands,grid,pairs,sides⟩)

def parseInput : TextParser Input := Prod.snd <$> parseGraph false

def readText {α} (parser : TextParser α) (path : System.FilePath) : IO α := do
  let source ← IO.FS.readFile path
  let words := (source.splitToList Char.isWhitespace).filter (· != "")
  match parser.run ⟨words.toArray,0⟩ with
  | .error e => throw (IO.userError e)
  | .ok (value,s) =>
    if s.pos != s.words.size then throw (IO.userError "trailing input tokens")
    return value

def readTable (path bitmap : System.FilePath) : IO (Nat × Input × ByteArray) := do
  let (unit,input) ← readText (parseGraph true) path
  let alive ← IO.FS.readBinFile bitmap
  if alive.size != input.states*input.states*input.bins*input.types then
    throw (IO.userError "wrong immutable bitmap size")
  if !(alive.data.all fun b ↦ b == 0 || b == 1) then throw (IO.userError "non-Boolean bitmap")
  return (unit,input,alive)

structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
abbrev BinaryParser := StateT Cursor (Except String)

def readUnsigned (length : Nat) : BinaryParser Nat := do
  let s ← get
  if s.pos+length > s.bytes.size then throw "truncated witness"
  let mut result := 0
  for i in [:length] do
    result := result + (s.bytes[s.pos+i]?.getD 0).toNat * 256^i
  set {s with pos := s.pos+length}
  pure result

def u32 : BinaryParser Nat := readUnsigned 4
def u64 : BinaryParser Nat := readUnsigned 8

def parseVertex (v2 : Bool) (dyadicUnit : Nat) : BinaryParser Vertex := do
  let pair ← u32
  let lo ← u64
  let hi ← u64
  let first ← u32
  let last ← u32
  let mask ← if v2 then u64 else u32
  let leftKnot ← u32
  let rightKnotEncoded ← u32
  pure ⟨pair,⟨(lo : ℚ)/dyadicUnit,(hi : ℚ)/dyadicUnit⟩,
    first,last,mask.toUInt64,leftKnot,rightKnotEncoded⟩

def parsePath : BinaryParser Path := do
  let type ← u32
  let count ← u32
  if count = 0 || count > 65536 then throw "invalid path size"
  let mut vertices := #[]
  for _ in [:count] do vertices := vertices.push (← u32)
  let mut links := #[]
  for _ in [:count-1] do links := links.push (← u32)
  pure ⟨type,vertices.toList,links.toList⟩

def parseCell (v2 : Bool) (unit bin : Nat) : BinaryParser Cell := do
  let count ← u32
  if count > 65536 then throw "invalid vertex count"
  let mut vertices := #[]
  for _ in [:count] do vertices := vertices.push (← parseVertex v2 unit)
  let pathCount ← u32
  if pathCount > (if v2 then 64 else 32) then throw "invalid row count"
  let mut paths := #[]
  for _ in [:pathCount] do paths := paths.push (← parsePath)
  pure ⟨bin,vertices,paths.toList⟩

def parseWitness (v2 : Bool) (unit geometry : Nat) : BinaryParser (List Cell) := do
  if (← u32) != (if v2 then 0x3243474c else 0x3143474c) then throw "invalid witness magic"
  if (← u32) != geometry then throw "wrong witness geometry"
  let mut cells := #[]
  let mut bin ← u32
  while bin != 0xffffffff do
    cells := cells.push (← parseCell v2 unit bin)
    bin ← u32
  let s ← get
  if s.pos != s.bytes.size then throw "trailing witness byte"
  pure cells.toList


def parseGeometry := parseWitness false unit48

end Berstein.GraphReplay
