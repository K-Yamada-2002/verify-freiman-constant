import Spectrum.Basic

/-!
# Copying a centered sequence (§4.2)

Copy the symmetric radius-n windows, separated by 2's. For each fixed
observation radius, every sufficiently late window either agrees with a
window of the original sequence or extends by 2's to a background sequence.
The uniform estimate avoids any choice of a maximizing subsequence.
-/

namespace Spectrum.Blocks
open Berstein HallRay.ContinuedFraction Filter
open scoped Topology

def two : PartialQuotient := ⟨2, by decide⟩

def anchor (n : ℕ) : ℤ := 4 * (n : ℤ)^2 + 8 * n + 1

def Inside (i : ℤ) (n : ℕ) : Prop :=
  anchor n - n ≤ i ∧ i ≤ anchor n + n

theorem separated {n m : ℕ} (hn : n < m) :
    anchor n + n + 4 < anchor m - m := by
  have h : (n : ℤ) + 1 ≤ m := by omega
  have hs := pow_le_pow_left₀ (by omega : 0 ≤ (n : ℤ) + 1) h 2
  unfold anchor
  nlinarith

theorem unique {i j : ℤ} {n m : ℕ} (hi : Inside i n) (hj : Inside j m)
    (hl : i-4 ≤ j) (hu : j ≤ i+4) : n = m := by
  unfold Inside at *
  rcases lt_trichotomy n m with h | h | h
  · have := separated h
    omega
  · exact h
  · have := separated h
    omega

noncomputable def copies (z : BiSequence) (i : ℤ) : PartialQuotient := by
  classical
  exact if h : ∃ n, Inside i n then z (i-anchor h.choose) else two

theorem inside_eq (z : BiSequence) {i : ℤ} {n : ℕ} (h : Inside i n) :
    copies z i = z (i-anchor n) := by
  have hex : ∃ m, Inside i m := ⟨n,h⟩
  rw [copies,dif_pos hex,unique hex.choose_spec h (by omega) (by omega)]

theorem inside_of_ne {z : BiSequence} {i : ℤ} (h : (copies z i).val ≠ 2) :
    ∃ n, Inside i n := by
  by_contra he
  rw [copies,dif_neg he] at h
  exact h rfl

theorem bad_copy {F : Language} {z : BiSequence} {x : ℝ} (hz : Centered F z x)
    {i : ℤ} (h : BadAt F (copies z) i) : ∃ n, i ≤ anchor n ∧ anchor n ≤ i+4 := by
  unfold BadAt at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h.no_two
  obtain ⟨n,hn⟩ := inside_of_ne h0
  have same (j : ℤ) (hj : (copies z j).val ≠ 2) (hl : i ≤ j) (hu : j ≤ i+4) :
      copies z j = z (j-anchor n) := by
    obtain ⟨m,hm⟩ := inside_of_ne hj
    rw [inside_eq z hm,unique hn hm (by omega) hu]
  rw [inside_eq z hn,same _ h1 (by omega) (by omega),same _ h2 (by omega) (by omega),
    same _ h3 (by omega) (by omega),same _ h4 (by omega) (by omega)] at h
  refine ⟨n,?_⟩
  by_contra hc
  apply hz.legal (i-anchor n) (by omega)
  unfold BadAt
  rw [show i-anchor n+1 = i+1-anchor n by omega,show i-anchor n+2 = i+2-anchor n by omega,
    show i-anchor n+3 = i+3-anchor n by omega,show i-anchor n+4 = i+4-anchor n by omega]
  exact h

/-- Agreement in a symmetric window, uniformly in both positions. -/
theorem close (z w : BiSequence) (i j : ℤ) (r : ℕ)
    (h : ∀ d : ℤ, -(r : ℤ) ≤ d → d ≤ (r : ℤ) → z (i+d) = w (j+d)) :
    |localValue z i - localValue w j| ≤ 2 * (1 / 4 : ℝ) ^ (r / 2) := by
  have hl : (List.range r).map (leftDigits z i) = (List.range r).map (leftDigits w j) := by
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    unfold leftDigits
    rw [show i-k-1 = i+(-(k : ℤ)-1) by omega,show j-k-1 = j+(-(k : ℤ)-1) by omega]
    exact h _ (by omega) (by omega)
  have hr : (List.range r).map (rightDigits z i) = (List.range r).map (rightDigits w j) := by
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    unfold rightDigits
    rw [add_assoc,add_assoc]
    exact h _ (by omega) (by omega)
  have ha := abs_le.mp (abs_value_zero_sub_le_of_common_prefix _ _ _ hl)
  have hb := abs_le.mp (abs_value_zero_sub_le_of_common_prefix _ _ _ hr)
  have hc : z i = w j := by simpa using h 0 (by omega) (by omega)
  rw [localValue,localValue,hc,one_div_pow]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def window (z : BiSequence) (i : ℤ) (r : ℕ) : BiSequence :=
  fun j => if -(r : ℤ) ≤ j ∧ j ≤ (r : ℤ) then z (i+j) else two

theorem window_mem {z : BiSequence} {i j : ℤ} {r : ℕ} (h : (window z i r j).val ≠ 2) :
    -(r : ℤ) ≤ j ∧ j ≤ (r : ℤ) := by
  by_contra he
  rw [window,if_neg he] at h
  exact h rfl

theorem far_background {F : Language} {z : BiSequence} {x : ℝ} (hz : Centered F z x)
    {N : ℕ} (hN : ∀ i : ℤ, i < -(N : ℤ) ∨ (N : ℤ) < i → (z i).val ≤ 3)
    {i : ℤ} {r : ℕ}
    (hfar : ¬ ∃ n, anchor n - N - r ≤ i ∧ i ≤ anchor n + N + r) :
    Background F (window (copies z) i r) := by
  constructor
  · intro j
    unfold window
    split
    next h =>
      by_cases he : (copies z (i+j)).val = 2
      · omega
      obtain ⟨n,hn⟩ := inside_of_ne he
      rw [inside_eq z hn]
      apply hN
      have : ¬ (anchor n - N - r ≤ i ∧ i ≤ anchor n + N + r) := fun hh => hfar ⟨n,hh⟩
      omega
    · decide
  · intro j hb
    unfold BadAt at hb
    obtain ⟨h0,_,_,_,h4⟩ := hb.no_two
    have hl := window_mem h0
    have hr := window_mem h4
    have h : BadAt F (copies z) (i+j) := by
      unfold window at hb
      simp only [if_pos hl, if_pos hr, if_pos (show -(r : ℤ) ≤ j+1 ∧ j+1 ≤ r by omega),
        if_pos (show -(r : ℤ) ≤ j+2 ∧ j+2 ≤ r by omega),
        if_pos (show -(r : ℤ) ≤ j+3 ∧ j+3 ≤ r by omega), ← add_assoc] at hb
      exact hb
    obtain ⟨n,hn⟩ := bad_copy hz h
    exact hfar ⟨n,by omega⟩

end Spectrum.Blocks
