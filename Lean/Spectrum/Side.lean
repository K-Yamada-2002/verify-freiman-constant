import Spectrum.Glue
import Berstein.SymbolicCylinders

/-! Identities for either side of the center, independent of the language. -/
namespace Freiman.Spectral
open Berstein HallRay.ContinuedFraction

variable (center : PartialQuotient)

/-- Digits viewed from a noncentral position towards the central digit. -/
def towardDigits (u v : ℕ → PartialQuotient) (k : ℕ) : ℕ → PartialQuotient :=
  fun j => if j < k then u (k - 1 - j) else if j = k then center else v (j - k - 1)

noncomputable def sideValue (u v : ℕ → PartialQuotient) (k : ℕ) : ℝ :=
  (u k).val + value 0 (towardDigits center u v k) + value 0 (fun j => u (k + 1 + j))

@[simp] theorem toward_before (u v : ℕ → PartialQuotient) (k j : ℕ) (hj : j < k) :
    towardDigits center u v k j = u (k - 1 - j) := by simp [towardDigits, hj]

@[simp] theorem toward_center (u v : ℕ → PartialQuotient) (k : ℕ) :
    towardDigits center u v k k = center := by simp [towardDigits]

@[simp] theorem toward_after (u v : ℕ → PartialQuotient) (k j : ℕ) :
    towardDigits center u v k (k + 1 + j) = v j := by
  have hlt : ¬ k + 1 + j < k := by omega
  have hne : k + 1 + j ≠ k := by omega
  simp only [towardDigits, hlt, hne, if_false]
  congr 1
  omega

theorem reverse_range_map (u : ℕ → PartialQuotient) (n : ℕ) :
    ((List.range n).map u).reverse = (List.range n).map (fun j => u (n - 1 - j)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem toward_take (u v : ℕ → PartialQuotient) (k m : ℕ) (hm : m ≤ k) :
    (List.range m).map (towardDigits center u v k) =
      ((List.range m).map (fun j => u (k - m + j))).reverse := by
  rw [reverse_range_map]
  apply List.map_congr_left
  intro j hj
  have hlt : j < m := List.mem_range.mp hj
  rw [toward_before center u v k j (by omega)]
  congr 1
  omega

theorem toward_prefix (u v : ℕ → PartialQuotient) (k : ℕ) (other : Word)
    (hv : (List.range other.length).map v = other) :
    (List.range (k + 1 + other.length)).map (towardDigits center u v k) =
      ((List.range k).map u).reverse ++ [center] ++ other := by
  rw [List.range_add, List.map_append, List.range_succ, List.map_append]
  rw [toward_take center u v k k le_rfl]
  simp [List.map_map, Function.comp_def, hv]

@[simp] theorem glue_pos (left right : ℕ → PartialQuotient) (k : ℕ) :
    glueAt center left right ((k : ℤ) + 1) = right k := by
  have hp : (0 : ℤ) < k + 1 := by omega
  rw [glueAt, if_neg (ne_of_gt hp), if_neg (not_lt.mpr hp.le)]
  congr 1
  omega

@[simp] theorem glue_neg (left right : ℕ → PartialQuotient) (k : ℕ) :
    glueAt center left right (-(k : ℤ) - 1) = left k := by
  have hn : -(k : ℤ) - 1 < 0 := by omega
  rw [glueAt, if_neg (ne_of_lt hn), if_pos hn]
  congr 1
  omega

theorem rightDigits_glue_pos (left right : ℕ → PartialQuotient) (k : ℕ) :
    rightDigits (glueAt center left right) ((k : ℤ) + 1) = fun j => right (k + 1 + j) := by
  funext j
  change glueAt center left right ((k : ℤ) + 1 + j + 1) = _
  have he : (k : ℤ) + 1 + j + 1 = ((k + 1 + j : ℕ) : ℤ) + 1 := by omega
  rw [he, glue_pos]

theorem leftDigits_glue_neg (left right : ℕ → PartialQuotient) (k : ℕ) :
    leftDigits (glueAt center left right) (-(k : ℤ) - 1) = fun j => left (k + 1 + j) := by
  funext j
  change glueAt center left right (-(k : ℤ) - 1 - j - 1) = _
  have he : -(k : ℤ) - 1 - j - 1 = -((k + 1 + j : ℕ) : ℤ) - 1 := by omega
  rw [he, glue_neg]

theorem leftDigits_glue_pos (left right : ℕ → PartialQuotient) (k : ℕ) :
    leftDigits (glueAt center left right) ((k : ℤ) + 1) = towardDigits center right left k := by
  funext j
  change glueAt center left right ((k : ℤ) + 1 - j - 1) = _
  rw [show (k : ℤ) + 1 - j - 1 = (k : ℤ) - j by ring]
  by_cases hj : j < k
  · have hp : (0 : ℤ) < k - j := by omega
    rw [toward_before center right left k j hj, glueAt, if_neg (ne_of_gt hp),
      if_neg (not_lt.mpr hp.le)]
    congr 1
    omega
  · by_cases he : j = k
    · subst j
      simp [towardDigits, glueAt]
    · have hn : (k : ℤ) - j < 0 := by omega
      rw [glueAt, if_neg (ne_of_lt hn), if_pos hn]
      simp only [towardDigits, hj, he, if_false]
      congr 1
      omega

theorem rightDigits_glue_neg (left right : ℕ → PartialQuotient) (k : ℕ) :
    rightDigits (glueAt center left right) (-(k : ℤ) - 1) = towardDigits center left right k := by
  funext j
  change glueAt center left right (-(k : ℤ) - 1 + j + 1) = _
  rw [show -(k : ℤ) - 1 + j + 1 = (j : ℤ) - k by ring]
  by_cases hj : j < k
  · have hn : (j : ℤ) - k < 0 := by omega
    rw [toward_before center left right k j hj, glueAt, if_neg (ne_of_lt hn), if_pos hn]
    congr 1
    omega
  · by_cases he : j = k
    · subst j
      simp [towardDigits, glueAt]
    · have hp : (0 : ℤ) < j - k := by omega
      rw [glueAt, if_neg (ne_of_gt hp), if_neg (not_lt.mpr hp.le)]
      simp only [towardDigits, hj, he, if_false]
      congr 1
      omega

theorem localValue_pos (left right : ℕ → PartialQuotient) (k : ℕ) :
    localValue (glueAt center left right) ((k : ℤ) + 1) = sideValue center right left k := by
  simp only [localValue, glue_pos, leftDigits_glue_pos, rightDigits_glue_pos, sideValue]

theorem localValue_neg (left right : ℕ → PartialQuotient) (k : ℕ) :
    localValue (glueAt center left right) (-(k : ℤ) - 1) = sideValue center left right k := by
  simp only [localValue, glue_neg, leftDigits_glue_neg, rightDigits_glue_neg, sideValue]
  ring


theorem prefix_take (w : Word) (u : ℕ → PartialQuotient)
    (hu : (List.range w.length).map u = w) (k : ℕ) (hk : k ≤ w.length) :
    (List.range k).map u = w.take k := by
  have h := congrArg (List.take k) hu
  simpa only [← List.map_take,List.take_range,min_eq_left hk] using h

theorem prefix_drop (w : Word) (u : ℕ → PartialQuotient)
    (hu : (List.range w.length).map u = w) (k : ℕ) :
    (List.range (w.length-k)).map (fun j => u (k+j)) = w.drop k := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hki : k+i < w.length := by simp at hi; omega
  have h := (beginsWith_iff_map_range w u).mpr hu ⟨k+i,hki⟩
  simpa using h

end Freiman.Spectral
