import HallRay.ContinuedFraction.Basic
import Berstein.IntervalArithmetic

/-!
# Checked quadratic extensions

The ordinary languages use √462 and √41667 respectively. Four of the
additional one-sided states also use the reference (√13 - 3)/2. Iterating
the same construction handles mixed derivatives without rounding.
We need only soundness, even if a supplied representation is redundant.
-/

namespace ClosedTable
namespace Exact

class Ops (K : Type) where
  ofRat : ℚ → K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  checkedInv : K → Option K
  nonneg : K → Bool

export Ops (ofRat add neg mul checkedInv nonneg)

variable {K : Type} [Ops K]

def sub (x y : K) : K := add x (neg y)
def le (x y : K) : Bool := nonneg (sub y x)

class Sound (K : Type) [Ops K] where
  eval : K → ℝ
  eval_ofRat : ∀ q : ℚ, eval (ofRat q) = q
  eval_add : ∀ x y, eval (add x y) = eval x + eval y
  eval_neg : ∀ x, eval (neg x) = -eval x
  eval_mul : ∀ x y, eval (mul x y) = eval x * eval y
  inv_mul : ∀ x y, checkedInv x = some y → eval x * eval y = 1
  nonneg_sound : ∀ x, nonneg x = true → 0 ≤ eval x

export Sound (eval eval_ofRat eval_add eval_neg eval_mul inv_mul nonneg_sound)

variable [Sound K]

theorem eval_sub (x y : K) : eval (sub x y) = eval x - eval y := by
  rw [sub,eval_add,eval_neg,sub_eq_add_neg]

theorem le_sound (x y : K) (h : le x y = true) : eval x ≤ eval y := by
  have := nonneg_sound (sub y x) h
  rwa [eval_sub,sub_nonneg] at this

theorem inv_sound (x y : K) (h : checkedInv x = some y) : eval y = (eval x)⁻¹ := by
  have := inv_mul x y h
  exact (inv_eq_of_mul_eq_one_right this).symm

instance : Ops ℚ where
  ofRat := id
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  checkedInv q := if q = 0 then none else some q⁻¹
  nonneg q := decide (0 ≤ q)

noncomputable instance : Sound ℚ where
  eval q := q
  eval_ofRat _ := rfl
  eval_add := Rat.cast_add
  eval_neg := Rat.cast_neg
  eval_mul := Rat.cast_mul
  inv_mul x y h := by
    change (if x = 0 then none else some x⁻¹) = some y at h
    split at h
    · contradiction
    next hx =>
      have := Option.some.inj h
      subst y
      exact_mod_cast mul_inv_cancel₀ hx
  nonneg_sound x h := by
    exact_mod_cast (of_decide_eq_true h : 0 ≤ x)

structure Quad (d : ℕ) (K : Type) where
  a : K
  b : K
  deriving Inhabited, Repr, DecidableEq

namespace Quad
variable {d : ℕ}

def norm (x : Quad d K) : K :=
  sub (mul x.a x.a) (mul (ofRat d) (mul x.b x.b))

instance : Ops (Quad d K) where
  ofRat q := ⟨ofRat q,ofRat 0⟩
  add x y := ⟨add x.a y.a,add x.b y.b⟩
  neg x := ⟨neg x.a,neg x.b⟩
  mul x y := ⟨add (mul x.a y.a) (mul (ofRat d) (mul x.b y.b)),
    add (mul x.a y.b) (mul x.b y.a)⟩
  checkedInv x := (checkedInv (norm x)).map fun i => ⟨mul x.a i, neg (mul x.b i)⟩
  nonneg x :=
    (nonneg x.a && nonneg x.b) ||
    (nonneg x.a && nonneg (norm x)) ||
    (nonneg x.b && nonneg (neg (norm x)))

noncomputable def real (x : Quad d K) : ℝ := eval x.a + eval x.b * Real.sqrt d

theorem norm_eval (x : Quad d K) :
    eval (norm x) = (eval x.a)^2 - (eval x.b * Real.sqrt d)^2 := by
  rw [norm,eval_sub,eval_mul,eval_mul,eval_ofRat,eval_mul,Rat.cast_natCast,
    mul_pow,Real.sq_sqrt (by positivity)]
  ring

noncomputable instance : Sound (Quad d K) where
  eval := real
  eval_ofRat q := by
    change eval (ofRat q : K) + eval (ofRat 0 : K) * Real.sqrt d = _
    rw [eval_ofRat,eval_ofRat,Rat.cast_zero,zero_mul,add_zero]
  eval_add x y := by
    change eval (add x.a y.a) + eval (add x.b y.b) * Real.sqrt d = _
    rw [eval_add,eval_add,real,real]
    ring
  eval_neg x := by
    change eval (neg x.a) + eval (neg x.b) * Real.sqrt d = _
    rw [eval_neg,eval_neg,real]
    ring
  eval_mul x y := by
    change eval (add (mul x.a y.a) (mul (ofRat d) (mul x.b y.b))) +
      eval (add (mul x.a y.b) (mul x.b y.a)) * Real.sqrt d = _
    simp only [eval_add,eval_mul,eval_ofRat,Rat.cast_natCast,real]
    linear_combination -(eval x.b * eval y.b) * Real.sq_sqrt (by positivity : (0:ℝ) ≤ d)
  inv_mul x y h := by
    change (checkedInv (norm x)).map (fun i => (⟨mul x.a i,neg (mul x.b i)⟩ : Quad d K))
      = some y at h
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    have hn := inv_mul _ _ hi
    rw [norm_eval] at hn
    simp only [real,eval_mul,eval_neg]
    linear_combination hn
  nonneg_sound x h := by
    change (nonneg x.a && nonneg x.b || nonneg x.a && nonneg (norm x) ||
      nonneg x.b && nonneg (neg (norm x))) = true at h
    simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    unfold real
    rcases h with (⟨ha,hb⟩ | ⟨ha,hn⟩) | ⟨hb,hn⟩
    · exact add_nonneg (nonneg_sound _ ha) (mul_nonneg (nonneg_sound _ hb) (Real.sqrt_nonneg _))
    · have hh := nonneg_sound _ hn
      rw [norm_eval] at hh
      nlinarith [nonneg_sound _ ha]
    · have hh := nonneg_sound _ hn
      rw [eval_neg,norm_eval] at hh
      nlinarith [mul_nonneg (nonneg_sound _ hb) (Real.sqrt_nonneg d)]

end Quad

open HallRay.ContinuedFraction Berstein

def cf : List ℕ → K → Option K
  | [], x => some x
  | a::w, x => (cf w x).bind (fun y => checkedInv (add (ofRat a) y))

theorem cf_sound (w : Word) (x y : K) (h : cf (w.map Subtype.val) x = some y) :
    eval y = tailMap w (eval x) := by
  induction w generalizing y with
  | nil =>
    simp only [List.map_nil,cf,Option.some.injEq] at h
    subst y
    rfl
  | cons a w ih =>
    rw [List.map_cons,cf] at h
    obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp h
    rw [inv_sound _ _ hy,eval_add,eval_ofRat,Rat.cast_natCast,ih v hv,tailMap_cons,one_div]

def contains (b : QBounds) (x : K) : Bool := le (ofRat b.lo) x && le x (ofRat b.hi)

theorem contains_sound (b : QBounds) (x : K) (h : contains b x = true) : b.mem (eval x) := by
  have hh := Bool.and_eq_true_iff.mp h
  constructor
  · simpa only [eval_ofRat] using le_sound _ _ hh.1
  · simpa only [eval_ofRat] using le_sound _ _ hh.2

end Exact
end ClosedTable
