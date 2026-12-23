import Spectrum.Basic

/-! Sections 4.1 and 4.3. Maximizing completions and the central shift. -/

namespace Spectrum
open Berstein HallRay.ContinuedFraction

theorem centered_of_sides {F : Language} {z : BiSequence} {x : ℝ} {a b : Word}
    (hl : Admissible F a (leftDigits z 0)) (hr : Admissible F b (rightDigits z 0))
    (hc : localValue z 0 = x) (hd : ∀ i, i ≠ 0 → localValue z i ≤ x) :
    Centered F z x := by
  refine ⟨hc, fun i => ?_, ⟨a.length + b.length, ?_⟩, ?_⟩
  · by_cases hi : i = 0
    · exact hi ▸ hc.le
    · exact hd i hi
  · intro i hi
    simp only [Nat.cast_add] at hi
    rcases hi with h | h
    · have hh := hl.2.1 (-i-1-a.length).toNat
      unfold leftDigits at hh
      rwa [show (0 : ℤ) - ↑(a.length + (-i-1-a.length).toNat) - 1 = i by omega] at hh
    · have hh := hr.2.1 (i-1-b.length).toNat
      unfold rightDigits at hh
      rwa [show (0 : ℤ) + ↑(b.length + (i-1-b.length).toNat) + 1 = i by omega] at hh
  · intro i hi hbad
    rcases hi with h | h
    · apply hl.2.2 (-i-5).toNat
      unfold BadAt at hbad
      convert hbad.reverse using 2 <;> unfold leftDigits <;> congr 2 <;> omega
    · apply hr.2.2 (i-1).toNat
      unfold BadAt at hbad
      convert hbad using 1 <;> unfold rightDigits <;> exact congrArg (fun j => (z j).val) (by omega)

def raiseCenter (z : BiSequence) (k : ℕ) : BiSequence :=
  fun i => if i = 0 then ⟨(z 0).val + k, by have := (z 0).property; omega⟩ else z i

theorem raiseCenter_off (z : BiSequence) (k : ℕ) (i : ℤ) (hi : i ≠ 0) :
    raiseCenter z k i = z i := if_neg hi

theorem left_unchanged (z : BiSequence) (k : ℕ) (i : ℤ) (hi : i ≤ 0) :
    leftDigits (raiseCenter z k) i = leftDigits z i := by
  funext j
  exact raiseCenter_off z k _ (by omega)

theorem right_unchanged (z : BiSequence) (k : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    rightDigits (raiseCenter z k) i = rightDigits z i := by
  funext j
  exact raiseCenter_off z k _ (by omega)

/-- Increasing the central digit increases the central local value by k.
At any other position only one fractional tail can change. -/
theorem Centered.raise {F : Language} {z : BiSequence} {x : ℝ}
    (h : Centered F z x) (k : ℕ) : Centered F (raiseCenter z k) (x+k) := by
  have hc : localValue (raiseCenter z k) 0 = x + k := by
    rw [localValue,left_unchanged z k 0 le_rfl,right_unchanged z k 0 le_rfl,
      ← h.center,localValue]
    simp only [raiseCenter, if_true, Nat.cast_add]
    ring
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · exact hi ▸ hc.le
    by_cases hk : k = 0
    · have he : raiseCenter z 0 = z := by
        funext j
        by_cases hj : j = 0
        · simp [raiseCenter,hj]
        · exact raiseCenter_off _ _ _ hj
      simpa only [hk,he,Nat.cast_zero,add_zero] using h.dominant i
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hh := h.dominant i
    rw [localValue] at hh
    rw [localValue,raiseCenter_off z k i hi]
    rcases lt_or_gt_of_ne hi with hn | hp
    · rw [left_unchanged z k i hn.le]
      linarith [(value_zero_mem_Icc (rightDigits (raiseCenter z k) i)).2,
        (value_zero_mem_Icc (rightDigits z i)).1]
    · rw [right_unchanged z k i hp.le]
      linarith [(value_zero_mem_Icc (leftDigits (raiseCenter z k) i)).2,
        (value_zero_mem_Icc (leftDigits z i)).1]
  · obtain ⟨N,hN⟩ := h.tails
    refine ⟨N,fun i hi => ?_⟩
    rw [raiseCenter_off _ _ _ (by omega)]
    exact hN i hi
  · intro i hi
    unfold BadAt
    rw [raiseCenter_off _ _ i (by omega),raiseCenter_off _ _ (i+1) (by omega),
        raiseCenter_off _ _ (i+2) (by omega),raiseCenter_off _ _ (i+3) (by omega),
        raiseCenter_off _ _ (i+4) (by omega)]
    exact h.legal i hi

end Spectrum
