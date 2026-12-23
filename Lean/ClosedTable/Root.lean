import ClosedTable.Successor

/-! Exact entry tests for a pair of actual words and an adopted target.
The root shape, scale ratio and both endpoints are checked independently. -/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphMeaning (coeffs coeffs_map)
open Freiman (Setup)

structure Root (F : Language) where
  left : Word
  right : Word
  leftIndex : Nat
  rightIndex : Nat
  bin : Nat
  type : Nat
  lo : Number F
  hi : Number F
  deriving Inhabited

namespace Root
variable {F : Language} {T : Table F}

def wordsCheck (w : Root F) : Bool :=
  decide (w.left ≠ [] ∧ w.right ≠ []) &&
    w.left.all (fun d => decide (d.val ≤ 4)) &&
    w.right.all (fun d => decide (d.val ≤ 4))

abbrev setup (w : Root F) (center : ℝ) (h : wordsCheck w = true) : Setup where
  left := w.left
  right := w.right
  left_nonempty := by
    simp only [wordsCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  right_nonempty := by
    simp only [wordsCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.2
  left_bound := by
    simp only [wordsCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact h.1.2
  right_bound := by
    simp only [wordsCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact h.2
  center := center

def shape (w : Word) : ℚ :=
  let m := coeffs (w.map Subtype.val)
  (m.d : ℚ)/m.c

theorem shape_cast (w : Word) : (shape w : ℝ) = denominatorRatio w := by
  simp only [shape,coeffs_map,denominatorRatio]
  push_cast
  rfl

def sideCheck (T : Table F) (w : Word) (i : Nat) : Bool :=
  let m := T.meaning i
  decide (i < T.input.states ∧ afterWord F 0 w = some m.state ∧
    (T.side i).parity = decide (w.length % 2 = 1) ∧
    m.shape.lo ≤ shape w ∧ shape w ≤ m.shape.hi)

def side (w : Word) (i : Nat) (h : sideCheck T w i = true) : RealSide T w := by
  simp only [sideCheck,decide_eq_true_eq] at h
  refine ⟨[],by simp,i,h.1,?_,?_,?_⟩
  · rw [List.append_nil]; exact h.2.1
  · rw [List.append_nil]; exact h.2.2.1
  · rw [List.append_nil,← shape_cast]
    exact ⟨Rat.cast_mono h.2.2.2.1,Rat.cast_mono h.2.2.2.2⟩

def sideEndpoint (T : Table F) (w : Word) (i : Nat) (p : ℚ) : Option (Number F) := do
  let lo ← cf (w.map Subtype.val) (T.start i)
  let hi ← cf (w.map Subtype.val) (T.finish i)
  pure (add (mul (ofRat (1-p)) lo) (mul (ofRat p) hi))

theorem sideEndpoint_eval {w : Word} {i : Nat} (hs : sideCheck T w i = true)
    (p : ℚ) (out : Number F) (h : sideEndpoint T w i p = some out) :
    eval out = (side w i hs).endpoint p := by
  let s := side w i hs
  unfold sideEndpoint at h
  obtain ⟨lo,hl,hh⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi,hu,he⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.pure_def,Option.some.injEq] at he
  subst out
  have hl' : eval lo = s.lowerValue := by
    rw [cf_sound _ _ _ hl,← s.oriented.1]
    simp only [s,side,RealSide.word,List.append_nil]
  have hh' : eval hi = s.upperValue := by
    rw [cf_sound _ _ _ hu,← s.oriented.2]
    simp only [s,side,RealSide.word,List.append_nil]
  rw [eval_add,eval_mul,eval_mul,eval_ofRat,eval_ofRat,Rat.cast_sub,Rat.cast_one,hl',hh']
  rfl

def endpoint (T : Table F) (n : Nat) (w : Root F) (p : ℚ) : Option (Number F) := do
  let l ← sideEndpoint T w.left w.leftIndex p
  let r ← sideEndpoint T w.right w.rightIndex p
  pure (add (add (ofRat n) l) r)

theorem endpoint_eval (n : Nat) (w : Root F)
    (hl : sideCheck T w.left w.leftIndex = true)
    (hr : sideCheck T w.right w.rightIndex = true)
    (p : ℚ) (out : Number F) (h : endpoint T n w p = some out) :
    eval out = (n : ℝ) + (side w.left w.leftIndex hl).endpoint p +
      (side w.right w.rightIndex hr).endpoint p := by
  unfold endpoint at h
  obtain ⟨l,hle,hh⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hre,he⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.pure_def,Option.some.injEq] at he
  subst out
  rw [eval_add,eval_add,eval_ofRat,Rat.cast_natCast,
    sideEndpoint_eval hl p l hle,sideEndpoint_eval hr p r hre]

def ratioCheck (T : Table F) (w : Root F) : Bool :=
  match rootScale w.left w.right (T.ref w.leftIndex) (T.ref w.rightIndex) with
  | none => false
  | some s => contains ⟨T.cut w.bin,T.cut (w.bin+1)⟩ s

theorem ratio_mem (w : Root F) (h : ratioCheck T w = true)
    (hl : sideCheck T w.left w.leftIndex = true)
    (hr : sideCheck T w.right w.rightIndex = true) :
    (side w.right w.rightIndex hr).scale / (side w.left w.leftIndex hl).scale ∈
      Set.Icc (T.exactCut w.bin) (T.exactCut (w.bin+1)) := by
  unfold ratioCheck at h
  split at h
  · contradiction
  next v hv =>
    have hb := contains_sound _ _ h
    rw [rootScale_eval _ _ _ _ _ (T.ref_mem _).1 (T.ref_mem _).1 hv] at hb
    simp only [RealSide.scale,RealSide.anchorValue,RealSide.word,side,List.append_nil]
    exact hb

def check (T : Table F) (n : Nat) (w : Root F) : Bool :=
  w.wordsCheck && sideCheck T w.left w.leftIndex && sideCheck T w.right w.rightIndex &&
    decide (w.bin < T.input.bins ∧ w.type < T.input.types) &&
    GraphCertificate.adopted T.input T.alive (w.leftIndex*T.input.states+w.rightIndex) w.bin w.type &&
    w.ratioCheck T &&
    decide (endpoint T n w (T.band w.type).lo = some w.lo ∧
      endpoint T n w (T.band w.type).hi = some w.hi)

/-- From a checked root to actual streams, with no assumptions about
unbounded continuations of the finite computation. -/
theorem realizes (ht : T.Verified) {n : Nat} {w : Root F} (hw : w.check T n = true)
    {x : ℝ} (hx : x ∈ Set.Icc (eval w.lo) (eval w.hi)) :
    ∃ a ∈ tailSet F w.left, ∃ b ∈ tailSet F w.right, x = n+a+b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hword,hl⟩,hr⟩,⟨hb,hy⟩⟩,had⟩,hs⟩,hlo,hhi⟩
  letI := setup w n hword
  let l := side w.left w.leftIndex hl
  let r := side w.right w.rightIndex hr
  have hratio := w.ratio_mem hs hl hr
  let s : RealState T := ⟨l,r,w.bin,hb,w.type,hy,had,hratio,
    ht.balance hb hratio,ht.bands _ hy⟩
  have he₁ : eval w.lo = s.endpoint s.band.lo := endpoint_eval n w hl hr _ _ hlo
  have he₂ : eval w.hi = s.endpoint s.band.hi := endpoint_eval n w hl hr _ _ hhi
  rw [he₁,he₂] at hx
  exact s.realizes (verified_successor ht) hx

end Root
end ClosedTable
