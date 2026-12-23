import Berstein.Markov

namespace Freiman
open Berstein HallRay.ContinuedFraction

/-- Glue two actual tails around an arbitrary positive integer. -/
def glueAt (center : PartialQuotient) (left right : ℕ → PartialQuotient) : BiSequence :=
  fun n => if n = 0 then center
    else if n < 0 then left (-n-1).toNat else right (n-1).toNat

@[simp] theorem glueAt_zero (c : PartialQuotient) (l r : ℕ → PartialQuotient) :
    glueAt c l r 0 = c := by simp [glueAt]

@[simp] theorem leftDigits_glueAt (c : PartialQuotient) (l r : ℕ → PartialQuotient) :
    leftDigits (glueAt c l r) 0 = l := by
  funext k
  have hn : -(k : ℤ)-1 < 0 := by omega
  simp only [leftDigits, zero_sub, glueAt, if_neg (ne_of_lt hn), if_pos hn]
  congr 1
  omega

@[simp] theorem rightDigits_glueAt (c : PartialQuotient) (l r : ℕ → PartialQuotient) :
    rightDigits (glueAt c l r) 0 = r := by
  funext k
  have hn : ¬ (k : ℤ)+1 < 0 := by omega
  have he : (k : ℤ)+1 ≠ 0 := by omega
  simp only [rightDigits, zero_add, glueAt, if_neg he, if_neg hn]
  congr 1
  omega

@[simp] theorem localValue_glueAt_zero (c : PartialQuotient) (l r : ℕ → PartialQuotient) :
    localValue (glueAt c l r) 0 = (c.val : ℝ)+value 0 l+value 0 r := by
  simp only [localValue, glueAt_zero, leftDigits_glueAt, rightDigits_glueAt]

end Freiman
