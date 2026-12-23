import Spectrum.Basic
import Berstein.AdmissiblePrefixes

/-! Suffix automata for the two languages. States 1–4 remember 3, 31,
313, 3131. The second language also uses 5–8 for 1, 13, 131, 1313.
All digits besides 1 and 3 reset the machine. -/
namespace Spectrum
open Berstein HallRay.ContinuedFraction
open Berstein.Forbidden31313 (pastDigit pastDigit_succ_zero pastDigit_succ_succ pastDigit_shift)

abbrev State := Fin 9

def step (F : Language) (s : State) (z : ℕ) : Option State :=
  if z = 1 then
    if s.val = 1 then some 2 else if s.val = 3 then some 4 else
    if F = .original then some 0 else
    if s.val = 6 then some 7 else if s.val = 8 then none else some 5
  else if z = 3 then
    if s.val = 2 then some 3 else if s.val = 4 then none else
    if F = .original then some 1 else
    if s.val = 5 then some 6 else if s.val = 7 then some 8 else some 1
  else some 0

/-- The arguments are in reverse chronological order. -/
def history (F : Language) (a b c d : ℕ) : State :=
  if a = 3 then
    if b = 1 ∧ c = 3 then
      if F = .extended ∧ d = 1 then 8 else 3
    else if F = .extended ∧ b = 1 then 6 else 1
  else if a = 1 then
    if b = 3 then
      if c = 1 ∧ d = 3 then 4 else
      if F = .extended ∧ c = 1 then 7 else 2
    else if F = .extended then 5 else 0
  else 0

private def code (n : ℕ) : Fin 3 := if n = 1 then 0 else if n = 3 then 2 else 1
private theorem code_one (n : ℕ) : (code n).val + 1 = 1 ↔ n = 1 := by
  unfold code
  split_ifs <;> simp_all
private theorem code_three (n : ℕ) : (code n).val + 1 = 3 ↔ n = 3 := by
  unfold code
  split_ifs <;> simp_all

set_option maxHeartbeats 3000000 in
theorem transition_history (F : Language) (a b c d z : ℕ) :
    step F (history F a b c d) z =
      if Bad F d c b a z then none else some (history F z a b c) := by
  have finite : ∀ i j k l m : Fin 3,
      step F (history F (i.val+1) (j.val+1) (k.val+1) (l.val+1)) (m.val+1) =
        if Bad F (l.val+1) (k.val+1) (j.val+1) (i.val+1) (m.val+1) then none
        else some (history F (m.val+1) (i.val+1) (j.val+1) (k.val+1)) := by
    cases F <;> decide +kernel
  have h := finite (code a) (code b) (code c) (code d) (code z)
  have bad : Bad F ((code d).val+1) ((code c).val+1) ((code b).val+1)
      ((code a).val+1) ((code z).val+1) ↔ Bad F d c b a z := by
    simp only [Bad,code_one,code_three]
  by_cases hb : Bad F d c b a z
  · rw [if_pos hb]
    rw [if_pos (bad.mpr hb)] at h
    simpa only [step,history,code_one,code_three] using! h
  · rw [if_neg hb]
    rw [if_neg (mt bad.mp hb)] at h
    simpa only [step,history,code_one,code_three] using! h

variable (F : Language)

def stateAt (u : ℕ → PartialQuotient) (n : ℕ) : State :=
  history F (pastDigit u n 0) (pastDigit u n 1) (pastDigit u n 2) (pastDigit u n 3)

@[simp] theorem stateAt_zero (u : ℕ → PartialQuotient) : stateAt F u 0 = 0 := by
  simp [stateAt, pastDigit, history]

theorem stateAt_four (u : ℕ → PartialQuotient) (n : ℕ) :
    stateAt F u (n+4) = history F (u (n+3)).val (u (n+2)).val (u (n+1)).val (u n).val := by
  simp [stateAt, pastDigit]

theorem no_bad_history (u : ℕ → PartialQuotient) (h : Legal F u) (n : ℕ) :
    ¬ Bad F (pastDigit u n 3) (pastDigit u n 2) (pastDigit u n 1) (pastDigit u n 0) (u n).val := by
  by_cases hn : 4 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    simpa [pastDigit] using h m
  · have h3 : ¬ 3 < n := by omega
    simp [Bad,pastDigit,h3]

theorem transition_stateAt (u : ℕ → PartialQuotient) (h : Legal F u) (n : ℕ) :
    step F (stateAt F u n) (u n).val = some (stateAt F u (n + 1)) := by
  rw [stateAt,transition_history,if_neg (no_bad_history F u h n)]
  simp only [stateAt,pastDigit_succ_zero,pastDigit_succ_succ]

theorem legal_of_steps (u : ℕ → PartialQuotient)
    (h : ∀ n, step F (stateAt F u n) (u n).val = some (stateAt F u (n+1))) :
    Legal F u := by
  intro n hb
  have hp := h (n+4)
  rw [stateAt_four,transition_history,if_pos hb] at hp
  contradiction

def afterWord (s : State) : Word → Option State
  | [] => some s
  | digit :: rest => (step F s digit.val).bind fun t => afterWord t rest

theorem afterWord_append (s : State) (a b : Word) :
    afterWord F s (a ++ b) = (afterWord F s a).bind (fun t => afterWord F t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons digit a ih =>
      simp only [List.cons_append, afterWord]
      cases h : step F s digit.val <;> simp [ih]

theorem afterWord_eq_stateAt (u : ℕ → PartialQuotient) (h : Legal F u) (n : ℕ) :
    afterWord F 0 ((List.range n).map u) = some (stateAt F u n) := by
  induction n with
  | zero => simp [afterWord]
  | succ n ih =>
      rw [List.range_succ, List.map_append, afterWord_append, ih]
      simp [afterWord, transition_stateAt F u h n]

theorem afterWord_eq_stateAt_from (u : ℕ → PartialQuotient) (h : Legal F u)
    (start length : ℕ) :
    afterWord F (stateAt F u start) ((List.range length).map (fun k => u (start + k))) =
      some (stateAt F u (start + length)) := by
  induction length with
  | zero => simp [afterWord]
  | succ length ih =>
      rw [List.range_succ, List.map_append, afterWord_append, ih]
      simp [afterWord, transition_stateAt F u h (start + length), Nat.add_assoc]

theorem afterWord_four (u : ℕ → PartialQuotient) (h : Legal F u) (n : ℕ) :
    afterWord F (stateAt F u n) [u n,u (n+1),u (n+2),u (n+3)] =
      some (history F (u (n+3)).val (u (n+2)).val (u (n+1)).val (u n).val) := by
  rw [← stateAt_four]
  exact afterWord_eq_stateAt_from F u h n 4

theorem afterWord_take_ne_none (s : State) (w : Word)
    (hw : afterWord F s w ≠ none) (n : ℕ) : afterWord F s (w.take n) ≠ none := by
  intro h
  apply hw
  rw [← List.take_append_drop n w, afterWord_append, h]
  rfl

theorem afterWord_twos_ne_none (s : State) (n : ℕ) :
    afterWord F s (List.replicate n twoDigit) ≠ none := by
  induction n generalizing s with
  | zero => simp [afterWord]
  | succ n ih =>
      have ht : step F s twoDigit.val = some 0 := rfl
      simpa only [List.replicate_succ, afterWord, ht, Option.bind_some] using ih 0

theorem all_prefixes_accepted_avoids (u : ℕ → PartialQuotient)
    (h : ∀ n, afterWord F 0 ((List.range n).map u) ≠ none) : Legal F u := by
  have hexact : ∀ n, afterWord F 0 ((List.range n).map u) = some (stateAt F u n) := by
    intro n
    induction n with
    | zero => simp [afterWord]
    | succ n ih =>
        have hs := h (n+1)
        rw [List.range_succ, List.map_append, afterWord_append, ih] at hs ⊢
        simp only [List.map_cons, List.map_nil, Option.bind_some, afterWord] at hs ⊢
        rw [stateAt, transition_history]
        split
        · rename_i hbad
          rw [stateAt, transition_history, if_pos hbad] at hs
          simp at hs
        · simp only [Option.bind_some]
          congr 1
          simp only [stateAt, pastDigit_succ_zero, pastDigit_succ_succ]
  apply legal_of_steps F u
  intro n
  have hn := hexact (n+1)
  rw [List.range_succ, List.map_append, afterWord_append, hexact n] at hn
  simpa [afterWord] using hn

theorem avoids_padTwo (w : Word) (hw : afterWord F 0 w ≠ none) : Legal F (padTwo w) := by
  apply all_prefixes_accepted_avoids
  intro n
  rw [prefix_padTwo, afterWord_append]
  cases hs : afterWord F 0 (w.take n) with
  | none => exact False.elim (afterWord_take_ne_none F 0 w hw n hs)
  | some s => exact afterWord_twos_ne_none F s _

theorem admissible_padTwo (w : Word) (hw : afterWord F 0 w ≠ none) :
    Admissible F w (padTwo w) := by
  refine ⟨?_, ?_, avoids_padTwo F w hw⟩
  · simp [prefix_padTwo]
  · intro n
    have hn : ¬ w.length+n < w.length := by omega
    simp only [padTwo, dif_neg hn]
    change (2 : ℕ) ≤ 3
    decide

theorem admissibleTail_append_subset (w v : Word) (hv : ∀ a ∈ v, a.val ≤ 3)
    {u : ℕ → PartialQuotient} (hu : Admissible F (w++v) u) : Admissible F w u := by
  refine ⟨(beginsWith_iff_map_range w u).mp
    (beginsWith_append_subset w v ((beginsWith_iff_map_range _ u).mpr hu.1)), ?_, hu.2.2⟩
  intro n
  by_cases hn : n < v.length
  · have hi : w.length+n < (w++v).length := by simp; omega
    have h := (beginsWith_iff_map_range _ u).mpr hu.1 ⟨w.length+n, hi⟩
    have h' : u (w.length+n) = v[n] := by simpa using h
    rw [h']
    exact hv _ (List.getElem_mem hn)
  · have h := hu.2.1 (n-v.length)
    have heq : (w++v).length+(n-v.length) = w.length+n := by simp; omega
    simpa only [heq] using h

/-- Every legal extension has an actual admissible infinite continuation. -/
theorem nonempty_admissible_extension (w v : Word) (hv : ∀ a ∈ v, a.val ≤ 3)
    (hlegal : afterWord F 0 (w++v) ≠ none) :
    ∃ u, Admissible F w u ∧ BeginsWith (w++v) u := by
  have h := admissible_padTwo F (w++v) hlegal
  exact ⟨padTwo (w++v), admissibleTail_append_subset F w v hv h,
    (beginsWith_iff_map_range _ _).mpr h.1⟩

end Spectrum
