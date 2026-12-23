import ClosedTable.Facts
import ClosedTable.Extrema
import Berstein.GraphNumericSound

/-! A real side of a table row retains its entire prefix. Two different
prefixes may have the same index but different values and scales. -/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphMeaning (sign_of_parity shape_transport)

variable {F : Language} {T : Table F} {root : Word}

structure RealSide (T : Table F) (root : Word) where
  extension : Word
  digits : ∀ a ∈ extension, a.val ≤ 3
  index : Nat
  index_lt : index < T.input.states
  legal : afterWord F 0 (root ++ extension) = some (T.meaning index).state
  parity : (T.side index).parity = decide ((root ++ extension).length % 2 = 1)
  shape : (T.meaning index).shape.mem (denominatorRatio (root ++ extension))

namespace RealSide
abbrev word (s : RealSide T root) : Word := root ++ s.extension
abbrev finite (s : RealSide T root) := T.side s.index
abbrev state (s : RealSide T root) := (T.meaning s.index).state
noncomputable def anchorValue (s : RealSide T root) : ℝ := eval (T.ref s.index)
noncomputable def scale (s : RealSide T root) : ℝ := Normalization.scale s.word s.anchorValue
noncomputable def lowerValue (s : RealSide T root) : ℝ := Cylinders.lowerValue F s.word s.state
noncomputable def upperValue (s : RealSide T root) : ℝ := Cylinders.upperValue F s.word s.state
noncomputable def endpoint (s : RealSide T root) (p : ℝ) : ℝ :=
  (1-p)*s.lowerValue+p*s.upperValue

theorem anchorValue_mem (s : RealSide T root) : s.anchorValue ∈ Set.Icc (0 : ℝ) 1 :=
  T.ref_mem s.index

theorem scale_pos (s : RealSide T root) : 0 < s.scale :=
  Normalization.scale_pos s.word s.anchorValue_mem.1

theorem lower_le_upper (s : RealSide T root) : s.lowerValue ≤ s.upperValue := min_le_max

theorem lower_lt_upper (s : RealSide T root) : s.lowerValue < s.upperValue := by
  apply min_lt_max.mpr
  intro h
  have hb := unit F s.state
  have he := injOn_tailMap_Icc s.word
    ⟨hb.1,hb.2.1.le.trans hb.2.2⟩ ⟨hb.1.trans hb.2.1.le,hb.2.2⟩ h
  exact hb.2.1.ne he

theorem endpoint_mem (s : RealSide T root) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    s.endpoint p ∈ Set.Icc s.lowerValue s.upperValue := by
  have hl := s.lower_le_upper
  unfold endpoint
  constructor
  · nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hl)]

theorem oriented (s : RealSide T root) :
    tailMap s.word (eval (T.start s.index)) = s.lowerValue ∧
    tailMap s.word (eval (T.finish s.index)) = s.upperValue := by
  have ht := tail_endpoints s.legal
  have h := first_last s.legal _ s.parity
  rw [ht.1.csInf_eq,ht.2.csSup_eq] at h
  exact h

noncomputable def rawValue (s : RealSide T root) (j : Nat) : ℝ := eval (T.raw s.index j)
noncomputable def normalizedValue (s : RealSide T root) (j : Nat) : ℝ :=
  tailMap s.word (s.rawValue j) / s.scale

theorem numeric_differences (s : RealSide T root) (h : T.Verified) :
    ∀ i < s.finite.tails.size, ∀ j < s.finite.tails.size,
      (s.finite.delta i j).mem (s.normalizedValue i-s.normalizedValue j) := by
  have hf := h.sides s.index s.index_lt
  have hshape : s.finite.shape.mem (denominatorRatio s.word) :=
    ⟨(Rat.cast_mono hf.outer.1).trans s.shape.1,s.shape.2.trans (Rat.cast_mono hf.outer.2.1)⟩
  have hd := GraphCertificate.checkPrepared_actual_differences s.finite s.word s.rawValue
    (h.prepared _ s.index_lt) hf.anchor hshape hf.outer.2.2 (fun i hi => (hf.rawBounds i hi).1)
    (fun i hi => (hf.rawBounds i hi).2) (sign_of_parity s.word s.finite.parity s.parity)
  have he : s.rawValue s.finite.anchor = s.anchorValue := congrArg eval hf.refEq
  simpa only [normalizedValue,scale,he] using hd

theorem transition_endpoint (s t : RealSide T root) {e : Nat}
    (hf : T.ChildFacts s.index e t.index) (hext : t.word = s.word ++ T.word e) (p : ℚ) :
    GraphCertificate.sideEndpointValue s.finite s.normalizedValue e p =
      t.endpoint (p : ℝ) / s.scale := by
  have hl : tailMap s.word (s.rawValue (T.tr s.index e).lowerId) = t.lowerValue := by
    rw [rawValue,cf_sound _ _ _ hf.lo,← tailMap_append,← hext,t.oriented.1]
  have hh : tailMap s.word (s.rawValue (T.tr s.index e).upperId) = t.upperValue := by
    rw [rawValue,cf_sound _ _ _ hf.hi,← tailMap_append,← hext,t.oriented.2]
  change (1-(p : ℝ))*s.normalizedValue (T.tr s.index e).lowerId +
    (p : ℝ)*s.normalizedValue (T.tr s.index e).upperId = _
  rw [normalizedValue,normalizedValue,hl,hh,endpoint]
  ring

theorem empty_endpoint (s : RealSide T root) (h : T.Verified) (p : ℚ) :
    GraphCertificate.sideEndpointValue s.finite s.normalizedValue 0 p =
      s.endpoint (p : ℝ) / s.scale :=
  s.transition_endpoint s (h.empty s.index_lt) (by rw [h.emptyWord,List.append_nil]) p

variable {e j : Nat}

def extend (s : RealSide T root) (f : T.ChildFacts s.index e j) : RealSide T root where
  extension := s.extension ++ T.word e
  digits := by
    intro a ha
    exact (List.mem_append.mp ha).elim (s.digits a) (f.digits a)
  index := j
  index_lt := f.index
  legal := by
    rw [← List.append_assoc,afterWord_append,s.legal,Option.bind_some]
    exact f.state
  parity := by
    rw [f.parity,s.parity]
    simp only [List.length_append]
    by_cases ha : (root.length+s.extension.length)%2=1 <;>
      by_cases hb : (T.word e).length%2=1 <;> simp [ha,hb] <;> omega
  shape := by
    rw [← List.append_assoc]
    exact shape_transport s.word (T.word e) _ _ s.shape f.nonneg f.shapeLo f.shapeHi

theorem extend_word (s : RealSide T root) (f : T.ChildFacts s.index e j) :
    (s.extend f).word = s.word ++ T.word e := by simp only [word,extend,List.append_assoc]

theorem extend_endpoint (s : RealSide T root) (f : T.ChildFacts s.index e j) (p : ℚ) :
    GraphCertificate.sideEndpointValue s.finite s.normalizedValue e p =
      (s.extend f).endpoint (p : ℝ) / s.scale :=
  s.transition_endpoint (s.extend f) f (s.extend_word f) p

theorem extend_scale (s : RealSide T root) (f : T.ChildFacts s.index e j) :
    (T.tr s.index e).derivative.mem ((s.extend f).scale/s.scale) ∧
    ((T.tr s.index e).constant ≠ 0 → (s.extend f).scale/s.scale =
      eval (T.constValue (T.tr s.index e).constant)) := by
  rw [scale,s.extend_word]
  exact f.transport s.word s.shape

end RealSide
end ClosedTable
