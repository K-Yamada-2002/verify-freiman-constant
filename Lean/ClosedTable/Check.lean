import ClosedTable.Transport
import Spectrum.Bounds
import Berstein.GraphCertificateFacts

/-!
# Semantic checks for the three closed tables

The reference used to normalize a derivative and the two endpoints of
the actual cylinder are kept separate. The same predicate accommodates
both languages, arbitrary rational partitions, and the endpoint table.
-/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphCertificate (Input Side Transition Cell checkGeometry checkPrepared)
open Berstein.GraphMeaning (shapeImage)

def first (F : Language) (s : State) (p : Bool) : Number F :=
  if p then upper F s else lower F s

def last (F : Language) (s : State) (p : Bool) : Number F :=
  if p then lower F s else upper F s

def zeta (F : Language) : Number F := ⟨⟨-3/2,0⟩,⟨1/2,0⟩⟩

structure Meaning (F : Language) where
  state : State
  shape : QBounds
  special : Bool
  raw : Array (Number F)
  deriving Inhabited

structure Table (F : Language) where
  input : Input
  alive : ByteArray
  sides : Array (Meaning F)
  extensions : Array Word
  cuts : Array ℚ
  constants : Array (Number F)
  deriving Inhabited

abbrev Cells := Nat → List Cell

namespace Table
variable {F : Language} (T : Table F)

abbrev side (i : Nat) : Side := T.input.sides[i]?.getD default
abbrev meaning (i : Nat) : Meaning F := T.sides[i]?.getD default
abbrev tr (i e : Nat) : Transition := (T.side i).transitions[e]?.getD default
abbrev word (e : Nat) : Word := T.extensions[e]?.getD []
abbrev raw (i j : Nat) : Number F := (T.meaning i).raw[j]?.getD default
abbrev cut (k : Nat) : ℚ := T.cuts[k]?.getD 0
abbrev band (k : Nat) : QBounds := T.input.bands[k]?.getD default
abbrev constValue (k : Nat) : Number F := T.constants[k]?.getD default
def start (i : Nat) := first F (T.meaning i).state (T.side i).parity
def finish (i : Nat) := last F (T.meaning i).state (T.side i).parity
def ref (i : Nat) := if (T.meaning i).special then zeta F else T.start i

def derivativeCheck (i e j : Nat) : Bool :=
  let w := (T.word e).map Subtype.val
  let x := T.ref i
  let y := T.ref j
  let m := T.meaning i
  let t := T.tr i e
  match derivativeAt w x y m.shape.lo, derivativeAt w x y m.shape.hi with
  | some dl, some dh =>
    contains t.derivative dl && contains t.derivative dh &&
    (if t.constant = 0 then true else
      decide (t.constant < T.constants.size ∧
        (m.shape.lo = m.shape.hi ∨ mul x (derivativeDen w y).1 = (derivativeDen w y).2) ∧
        dl = T.constValue t.constant))
  | _, _ => false

def activeCheck (i e j : Nat) : Bool :=
  let w := T.word e
  let l := w.map Subtype.val
  let m := T.meaning i
  let c := T.meaning j
  let t := T.tr i e
  decide (j < T.input.states ∧
    afterWord F m.state w = some c.state ∧
    (T.side j).parity = ((T.side i).parity != decide (w.length % 2 = 1)) ∧
    t.lowerId < m.raw.size ∧ t.upperId < m.raw.size ∧
    cf l (T.start j) = some (T.raw i t.lowerId) ∧
    cf l (T.finish j) = some (T.raw i t.upperId) ∧
    (c.shape.lo ≤ shapeImage l m.shape.lo ∧ shapeImage l m.shape.lo ≤ c.shape.hi) ∧
    (c.shape.lo ≤ shapeImage l m.shape.hi ∧ shapeImage l m.shape.hi ≤ c.shape.hi)) &&
  T.derivativeCheck i e j

def checkTransition (i e : Nat) : Bool :=
  if (T.tr i e).state < 0 then true else T.activeCheck i e (T.tr i e).state.toNat

def checkSide (i : Nat) : Bool :=
  let s := T.side i
  let m := T.meaning i
  decide ((0 ≤ m.shape.lo ∧ m.shape.lo ≤ m.shape.hi ∧ m.shape.hi ≤ 1) ∧
    (s.shape.lo ≤ m.shape.lo ∧ m.shape.hi ≤ s.shape.hi ∧ 0 ≤ s.shape.lo) ∧
    m.raw.size = s.tails.size ∧ s.transitions.size = T.input.extensions ∧
    s.anchor < s.tails.size ∧ T.raw i s.anchor = T.ref i ∧ (T.tr i 0).state = (i : Int)) &&
  (List.range s.tails.size).all (fun j =>
    contains (s.tails[j]?.getD default) (T.raw i j) && contains ⟨0,1⟩ (T.raw i j)) &&
  (List.range T.input.extensions).all (T.checkTransition i)

def dimensions : Bool :=
  decide (T.input.states = T.input.sides.size ∧ T.input.states = T.sides.size ∧
    T.input.extensions = T.extensions.size ∧ T.input.grid.size = T.input.bins+1 ∧
    T.input.bands.size = T.input.types ∧ T.cuts.size = T.input.grid.size ∧
    0 < T.input.extensions ∧ T.word 0 = [])

def checkCuts : Bool :=
  (List.range (T.input.bins+1)).all (fun k =>
    let b := T.input.grid[k]?.getD default
    decide (b.lo ≤ T.cut k ∧ T.cut k ≤ b.hi ∧ 1/10000 ≤ T.cut k ∧ T.cut k ≤ 10000))

def semanticCheck : Bool :=
  T.dimensions &&
  (List.range T.input.extensions).all (fun e =>
    (T.word e).all (fun d => decide (d.val ≤ 3))) &&
  (List.range T.input.pairs.size).all (fun k =>
    let p := T.input.pairs[k]?.getD default
    decide (p.left < T.input.extensions ∧ p.right < T.input.extensions ∧
      0 < (T.word p.left).length+(T.word p.right).length)) &&
  (List.range T.input.types).all (fun k =>
    let b := T.band k
    decide (0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 1)) &&
  T.checkCuts &&
  (List.range T.input.states).all T.checkSide

/-- Replay evaluates the last conjunct one geometry at a time. -/
def check (cells : Cells) : Bool :=
  T.semanticCheck && T.input.sides.all checkPrepared &&
  (List.range (T.input.states*T.input.states)).all
    (fun g => checkGeometry T.input T.alive g (cells g))

end Table
end ClosedTable
