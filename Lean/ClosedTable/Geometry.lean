import Berstein.IntervalArithmetic
import Berstein.Normalization
import Berstein.FractionalLinear
import HallRay.ContinuedFraction.PrefixGrowth

/-! Language-independent geometry shared by the table proofs. The
existing namespace keeps the public names of the original lemmas. -/
namespace Berstein.GraphMeaning
open HallRay.ContinuedFraction

structure Coeffs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq, Inhabited

def coeffs : List Nat → Coeffs
  | [] => ⟨0,1,1,0⟩
  | d::w => let m := coeffs w; ⟨m.c,m.d,d*m.c+m.a,d*m.d+m.b⟩

def shapeImage (w : List Nat) (r : ℚ) : ℚ :=
  let m := coeffs w
  (m.d+m.b*r)/(m.c+m.a*r)

theorem sign_of_parity (w : Word) (p : Bool) (hp : p = decide (w.length % 2 = 1)) :
    (-1 : ℝ)^w.length = if p then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases h : w.length % 2 = 1
  · have he : p = true := by simpa [h] using hp
    simp [he,h]
  · have he : p = false := by simpa [h] using hp
    have hz : w.length % 2 = 0 := by omega
    simp [he,hz]

theorem tailMap_le_of_signed_difference (w : Word) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (-1 : ℝ)^w.length*(x-y) ≤ 0) :
    tailMap w x ≤ tailMap w y := by
  apply sub_nonpos.mp
  rw [Normalization.tailMap_sub w hx hy]
  exact div_nonpos_of_nonpos_of_nonneg h (by positivity)

theorem coeffs_map (w : Word) : coeffs (w.map Subtype.val) =
    ⟨(mobiusCoeffs w).A, (mobiusCoeffs w).B, (mobiusCoeffs w).C, (mobiusCoeffs w).D⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, coeffs, ih, mobiusCoeffs]

theorem denominatorRatio_append (u v : Word) : denominatorRatio (u++v) =
    ((mobiusCoeffs v).D+(mobiusCoeffs v).B*denominatorRatio u) /
      ((mobiusCoeffs v).C+(mobiusCoeffs v).A*denominatorRatio u) := by
  have hC : (0 : ℝ) < (mobiusCoeffs u).C := by exact_mod_cast mobius_C_pos u
  have hCv : (0 : ℝ) < (mobiusCoeffs v).C := by exact_mod_cast mobius_C_pos v
  have hnew : (0 : ℝ) < (mobiusCoeffs (u++v)).C := by exact_mod_cast mobius_C_pos (u++v)
  rw [mobiusCoeffs_append] at hnew
  unfold denominatorRatio
  rw [mobiusCoeffs_append]
  push_cast at hnew ⊢
  field_simp [ne_of_gt hC, ne_of_gt hnew]

theorem shapeImage_cast (v : Word) (r : ℚ) : (shapeImage (v.map Subtype.val) r : ℝ) =
    ((mobiusCoeffs v).D+(mobiusCoeffs v).B*(r : ℝ)) /
      ((mobiusCoeffs v).C+(mobiusCoeffs v).A*(r : ℝ)) := by
  simp only [shapeImage, coeffs_map]
  push_cast
  rfl

theorem shape_transport (u v : Word) (parent child : QBounds)
    (hparent : parent.mem (denominatorRatio u)) (hp : 0 ≤ parent.lo)
    (hl : child.lo ≤ shapeImage (v.map Subtype.val) parent.lo ∧
      shapeImage (v.map Subtype.val) parent.lo ≤ child.hi)
    (hh : child.lo ≤ shapeImage (v.map Subtype.val) parent.hi ∧
      shapeImage (v.map Subtype.val) parent.hi ≤ child.hi) :
    child.mem (denominatorRatio (u++v)) := by
  have hlo : (0 : ℝ) ≤ parent.lo := by exact_mod_cast hp
  have hhi : (0 : ℝ) ≤ parent.hi := hlo.trans (hparent.1.trans hparent.2)
  have hC : (0 : ℝ) < (mobiusCoeffs v).C := by exact_mod_cast mobius_C_pos v
  have hA : (0 : ℝ) ≤ (mobiusCoeffs v).A := by positivity
  have hl' : child.mem (shapeImage (v.map Subtype.val) parent.lo) := by
    unfold QBounds.mem
    exact_mod_cast hl
  have hh' : child.mem (shapeImage (v.map Subtype.val) parent.hi) := by
    unfold QBounds.mem
    exact_mod_cast hh
  rw [shapeImage_cast] at hl' hh'
  rw [denominatorRatio_append]
  exact FractionalLinear.enclosure hparent
    (add_pos_of_pos_of_nonneg hC (mul_nonneg hA hlo))
    (add_pos_of_pos_of_nonneg hC (mul_nonneg hA hhi))
    (add_pos_of_pos_of_nonneg hC (mul_nonneg hA (denominatorRatio_mem_Icc u).1)) hl' hh'

theorem scale_append_ratio (u v : Word) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Normalization.scale (u++v) y / Normalization.scale u x =
      ((1+denominatorRatio u*x) /
        (((mobiusCoeffs v).C+(mobiusCoeffs v).D*y) +
          denominatorRatio u*((mobiusCoeffs v).A+(mobiusCoeffs v).B*y)))^2 := by
  have hC : (0 : ℝ) < (mobiusCoeffs u).C := by exact_mod_cast mobius_C_pos u
  have hCv : (0 : ℝ) < (mobiusCoeffs v).C := by exact_mod_cast mobius_C_pos v
  have hnewC : (0 : ℝ) < (mobiusCoeffs (u++v)).C := by exact_mod_cast mobius_C_pos (u++v)
  have hxden : (0 : ℝ) < (mobiusCoeffs u).C+(mobiusCoeffs u).D*x := by positivity
  have hyden : (0 : ℝ) < (mobiusCoeffs (u++v)).C+(mobiusCoeffs (u++v)).D*y := by positivity
  unfold Normalization.scale denominatorRatio
  rw [mobiusCoeffs_append] at hyden ⊢
  push_cast at hyden ⊢
  field_simp [ne_of_gt hC, ne_of_gt hxden, ne_of_gt hyden]
  ring

/-- Recover the common band parameter from any point between two positively
oriented affine endpoints. -/
theorem affine_parameter {a width lo hi x : ℝ} (hw : 0 < width)
    (hx : x ∈ Set.Icc (a+lo*width) (a+hi*width)) :
    ∃ p ∈ Set.Icc lo hi, x = a+p*width := by
  refine ⟨(x-a)/width,⟨?_,?_⟩,?_⟩
  · apply (le_div_iff₀ hw).mpr
    linarith [hx.1]
  · apply (div_le_iff₀ hw).mpr
    linarith [hx.2]
  · rw [div_mul_cancel₀ _ (ne_of_gt hw)]
    ring

end Berstein.GraphMeaning
