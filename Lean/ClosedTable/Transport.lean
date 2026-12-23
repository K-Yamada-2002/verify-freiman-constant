import ClosedTable.Arithmetic
import ClosedTable.Geometry

/-!
# Exact shape and scale transport

The two coefficients of the fractional-linear denominator are evaluated
in any checked scalar representation. In particular the derivative
reference need not be the minimizing endpoint of the cylinder.
-/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Exact
open Berstein.GraphMeaning (coeffs coeffs_map scale_append_ratio)
variable {K : Type} [Ops K]

def derivativeDen (w : List Nat) (y : K) : K × K :=
  let m := coeffs w
  (add (ofRat m.c) (mul (ofRat m.d) y),
   add (ofRat m.a) (mul (ofRat m.b) y))

def derivativeAt (w : List Nat) (x y : K) (r : ℚ) : Option K := do
  let (d₀,d₁) := derivativeDen w y
  let inverse ← checkedInv (add d₀ (mul (ofRat r) d₁))
  let quotient := mul (add (ofRat 1) (mul (ofRat r) x)) inverse
  pure (mul quotient quotient)

variable [Sound K]

/-- The stored derivative evaluation is the squared real fractional-linear
expression at the checked parent shape endpoint. -/
theorem derivativeAt_sound (w : List Nat) (x y z : K) (r : ℚ)
    (h : derivativeAt w x y r = some z) :
    (eval z) = ((1+(r : ℝ)*(eval x)) /
      ((eval (derivativeDen w y).1)+(r : ℝ)*(eval (derivativeDen w y).2)))^2 := by
  unfold derivativeAt at h
  cases hi : checkedInv
      (add (derivativeDen w y).1
        (mul (ofRat r) (derivativeDen w y).2)) with
  | none => simp [hi] at h
  | some v =>
      simp only [hi, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq] at h
      subst z
      have hv := inv_sound _ _ hi
      simp only [eval_add, eval_mul,
        eval_ofRat] at hv
      simp only [eval_mul, eval_add, Rat.cast_one,
        eval_ofRat, hv, div_eq_mul_inv, pow_two]


theorem derivativeDen_eval (v : Word) (y : K) :
    (eval (derivativeDen (v.map Subtype.val) y).1) =
      (mobiusCoeffs v).C+(mobiusCoeffs v).D*(eval y) ∧
    (eval (derivativeDen (v.map Subtype.val) y).2) =
      (mobiusCoeffs v).A+(mobiusCoeffs v).B*(eval y) := by
  simp only [derivativeDen, coeffs_map, eval_add,
    eval_mul, eval_ofRat]
  push_cast
  exact ⟨rfl, rfl⟩

/-- Checked derivative values at both shape corners bound the actual
change of anchor scale throughout the whole parameter interval. -/
theorem derivative_transport (u v : Word) (parent out : QBounds)
    (x y dl dh : K) (hx : 0 ≤ (eval x)) (hy : 0 ≤ (eval y))
    (hparent : parent.mem (denominatorRatio u)) (hp : 0 ≤ parent.lo)
    (hl : derivativeAt (v.map Subtype.val) x y parent.lo = some dl)
    (hh : derivativeAt (v.map Subtype.val) x y parent.hi = some dh)
    (hlo : out.mem (eval dl)) (hhi : out.mem (eval dh)) :
    out.mem (Normalization.scale (u++v) (eval y) / Normalization.scale u (eval x)) := by
  have hd := derivativeDen_eval v y
  rw [derivativeAt_sound _ _ _ _ _ hl, hd.1, hd.2] at hlo
  rw [derivativeAt_sound _ _ _ _ _ hh, hd.1, hd.2] at hhi
  rw [scale_append_ratio u v hx hy]
  have hp0 : (0 : ℝ) ≤ parent.lo := by exact_mod_cast hp
  have hp1 : (0 : ℝ) ≤ parent.hi := hp0.trans (hparent.1.trans hparent.2)
  have hr : 0 ≤ denominatorRatio u := (denominatorRatio_mem_Icc u).1
  have hC : (0 : ℝ) < (mobiusCoeffs v).C := by exact_mod_cast mobius_C_pos v
  have hd0 : (0 : ℝ) < (mobiusCoeffs v).C+(mobiusCoeffs v).D*(eval y) := by positivity
  have hd1 : (0 : ℝ) ≤ (mobiusCoeffs v).A+(mobiusCoeffs v).B*(eval y) := by positivity
  change _ ∈ Set.Icc (out.lo : ℝ) (out.hi : ℝ)
  change _ ∈ Set.Icc (out.lo : ℝ) (out.hi : ℝ) at hlo hhi
  simpa only [mul_comm] using FractionalLinear.square_fractional_enclosure hparent
    (add_pos_of_pos_of_nonneg hd0 (mul_nonneg hd1 hp0))
    (add_pos_of_pos_of_nonneg hd0 (mul_nonneg hd1 hp1))
    (add_pos_of_pos_of_nonneg hd0 (mul_nonneg hd1 hr))
    (show 0 ≤ 1+(eval x)*(parent.lo : ℝ) by nlinarith [mul_nonneg hx hp0])
    (show 0 ≤ 1+(eval x)*(parent.hi : ℝ) by nlinarith [mul_nonneg hx hp1])
    (by simpa only [mul_comm] using hlo) (by simpa only [mul_comm] using hhi)

/-- A fixed denominator ratio already determines the derivative. This
applies to the first four named states of the endpoint table. -/
theorem derivative_singleton (u v : Word) (x y k : K) (b : QBounds)
    (hx : 0 ≤ eval x) (hy : 0 ≤ eval y)
    (hshape : b.mem (denominatorRatio u)) (he : b.lo = b.hi)
    (hk : derivativeAt (v.map Subtype.val) x y b.lo = some k) :
    Normalization.scale (u++v) (eval y) / Normalization.scale u (eval x) = eval k := by
  have hd := derivativeDen_eval v y
  have hu : denominatorRatio u = (b.lo : ℝ) :=
    le_antisymm (hshape.2.trans (Rat.cast_mono he.ge)) hshape.1
  rw [scale_append_ratio u v hx hy,hu,derivativeAt_sound _ _ _ _ _ hk,hd.1,hd.2]

/-- On a nondegenerate shape interval a constant tag is justified by an
exact cross-product identity. -/
theorem derivative_constant (u v : Word) (x y k : K) (r₀ : ℚ)
    (hx : 0 ≤ (eval x)) (hy : 0 ≤ (eval y)) (hr₀ : 0 ≤ r₀)
    (hcross : mul x (derivativeDen (v.map Subtype.val) y).1 =
      (derivativeDen (v.map Subtype.val) y).2)
    (hk : derivativeAt (v.map Subtype.val) x y r₀ = some k) :
    Normalization.scale (u++v) (eval y) / Normalization.scale u (eval x) = (eval k) := by
  let d₀ := (eval (derivativeDen (v.map Subtype.val) y).1)
  let d₁ := (eval (derivativeDen (v.map Subtype.val) y).2)
  have hd := derivativeDen_eval v y
  have hC : (0 : ℝ) < (mobiusCoeffs v).C := by exact_mod_cast mobius_C_pos v
  have hpos : 0 < d₀ := by dsimp [d₀]; rw [hd.1]; positivity
  have hnonneg : 0 ≤ d₁ := by dsimp [d₁]; rw [hd.2]; positivity
  have hc : (eval x)*d₀ = 1*d₁ := by
    have h := congrArg eval hcross
    simpa only [eval_mul, one_mul] using h
  have hr : 0 ≤ denominatorRatio u := (denominatorRatio_mem_Icc u).1
  have hz : (0 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hact : (1+denominatorRatio u*(eval x))/(d₀+denominatorRatio u*d₁) = 1/d₀ := by
    simpa only [mul_comm] using FractionalLinear.constant_of_cross_eq (ne_of_gt hpos)
      (ne_of_gt (add_pos_of_pos_of_nonneg hpos (mul_nonneg hnonneg hr))) hc
  have hcorner : (1+(r₀ : ℝ)*(eval x))/(d₀+(r₀ : ℝ)*d₁) = 1/d₀ := by
    simpa only [mul_comm] using FractionalLinear.constant_of_cross_eq (ne_of_gt hpos)
      (ne_of_gt (add_pos_of_pos_of_nonneg hpos (mul_nonneg hnonneg hz))) hc
  rw [scale_append_ratio u v hx hy, ← hd.1, ← hd.2]
  change ((1+denominatorRatio u*(eval x))/(d₀+denominatorRatio u*d₁))^2 = (eval k)
  rw [hact]
  have he := derivativeAt_sound _ _ _ _ _ hk
  change (eval k) = ((1+(r₀ : ℝ)*(eval x))/(d₀+(r₀ : ℝ)*d₁))^2 at he
  rw [hcorner] at he
  exact he.symm

def denominator (w : Word) (x : K) : K :=
  (derivativeDen (w.map Subtype.val) x).1

theorem denominator_eval (w : Word) (x : K) :
    eval (denominator w x) = (mobiusCoeffs w).C+(mobiusCoeffs w).D*(eval x) :=
  (derivativeDen_eval w x).1

def rootScale (a b : Word) (x y : K) : Option K := do
  let inv ← checkedInv (denominator b y)
  let quotient := mul (denominator a x) inv
  pure (mul quotient quotient)

theorem rootScale_eval (a b : Word) (x y out : K)
    (hx : 0 ≤ (eval x)) (hy : 0 ≤ (eval y)) (h : rootScale a b x y = some out) :
    (eval out) = Normalization.scale b (eval y) / Normalization.scale a (eval x) := by
  unfold rootScale at h
  cases hi : checkedInv (denominator b y) with
  | none => simp [hi] at h
  | some inv =>
    simp [hi] at h
    subst out
    simp only [eval_mul,
      inv_sound _ _ hi,denominator_eval]
    have ha : (0 : ℝ) < (mobiusCoeffs a).C+(mobiusCoeffs a).D*(eval x) := by
      have hc : (0 : ℝ) < (mobiusCoeffs a).C := by exact_mod_cast mobius_C_pos a
      positivity
    have hb : (0 : ℝ) < (mobiusCoeffs b).C+(mobiusCoeffs b).D*(eval y) := by
      have hc : (0 : ℝ) < (mobiusCoeffs b).C := by exact_mod_cast mobius_C_pos b
      positivity
    unfold Normalization.scale
    field_simp [ne_of_gt ha,ne_of_gt hb]

end ClosedTable
