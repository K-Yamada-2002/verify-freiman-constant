import Intervals.Printed

/-! Kernel reduction for the local part of each appendix row. These
computations use the actual printed words, without ancestor substitution
or any table data. -/
namespace Intervals.Printed
open Berstein HallRay.ContinuedFraction Spectrum ClosedTable ClosedTable.Exact

variable {F : Language}

def cert (v : Printed F) : Spectrum.Certificate F :=
  ⟨v.left,v.right,v.center,(afterWord F 0 v.left).getD 0,
    (afterWord F 0 v.right).getD 0,v.lower⟩

def localCheck (v : Printed F) : Bool :=
  v.cert.check && decide (0 ≤ v.p ∧ v.p < v.q ∧ v.q ≤ 1) &&
  match shifted F v.center.val v.left v.right v.p, shifted F v.center.val v.left v.right v.q with
  | some l,some h => le l v.lower && le v.lower v.upper && le v.upper h
  | _,_ => false

structure LocalFacts (v : Printed F) : Prop where
  relative : 0 ≤ v.p ∧ v.p < v.q ∧ v.q ≤ 1
  ordered : eval v.lower ≤ eval v.upper
  inside : ∀ x ∈ Set.Icc (eval v.lower) (eval v.upper),
    x-v.center.val ∈ J F v.left v.right v.p v.q
  background : eval (backgroundValue F) ≤ eval v.lower
  noncentral : ∀ l u, Admissible F v.left l → Admissible F v.right u →
    ∀ i : ℤ, i ≠ 0 → localValue (Freiman.glueAt v.center l u) i ≤ eval v.lower

theorem local_sound {v : Printed F} (h : v.localCheck = true) : v.LocalFacts := by
  simp only [localCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,he⟩ := h
  split at he
  · rename_i a b ha hb
    simp only [Bool.and_eq_true] at he
    have hl := le_sound _ _ he.1.1
    have hu := le_sound _ _ he.2
    rw [shifted_eval ha] at hl
    rw [shifted_eval hb] at hu
    refine ⟨hp,le_sound _ _ he.1.2,?_,Certificate.background hc,?_⟩
    · intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · exact Certificate.noncentral hc
  · contradiction

private theorem split_rows {vs : List (Printed F)}
    (h : (vs.take 4).all localCheck = true) (t : (vs.drop 4).all localCheck = true) :
    vs.all localCheck = true := by
  rw [← List.take_append_drop 4 vs,List.all_append,h,t]
  rfl

-- Keep kernel evaluation within a small working set even on a fresh build.
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem upper_local (v) (hv : v ∈ upperGroup) : LocalFacts v := by
  have h : upperGroup.all localCheck = true := by
    iterate 3
      apply split_rows
      · as_aux_lemma => decide +kernel
    decide +kernel
  exact local_sound (List.all_eq_true.mp h v hv)

theorem extended_local (v) (hv : v ∈ extendedGroup) : LocalFacts v := by
  have h : extendedGroup.all localCheck = true := by
    iterate 2
      apply split_rows
      · as_aux_lemma => decide +kernel
    decide +kernel
  exact local_sound (List.all_eq_true.mp h v hv)

theorem ray_local (v) (hv : v ∈ ray) : LocalFacts v := by
  have h : ray.all localCheck = true := by
    iterate 13
      apply split_rows
      · as_aux_lemma => decide +kernel
    decide +kernel
  exact local_sound (List.all_eq_true.mp h v hv)

end Intervals.Printed
