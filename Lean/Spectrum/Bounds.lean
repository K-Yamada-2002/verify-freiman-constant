import Spectrum.Language
import ClosedTable.Arithmetic

/-!
# The two sets of tail extrema (§§5.1 and 6.3)

The endpoint formulae are validated against every automaton step. Only
rational comparisons and the checked order on quadratic extensions enter
the executable tests. Finite-prefix propagation and contraction justify
using them at arbitrary positions of actual infinite sequences.
-/
namespace Spectrum
open HallRay.ContinuedFraction Berstein ClosedTable.Exact

def radicand : Language → ℕ
  | .original => 462
  | .extended => 41667

abbrev Number (F : Language) := Quad 13 (Quad (radicand F) ℚ)

def quadratic {F : Language} (a b : ℚ) : Number F := ⟨⟨a,b⟩,⟨0,0⟩⟩

theorem eval_quadratic {F : Language} (a b : ℚ) :
    eval (quadratic (F := F) a b) = (a : ℝ) + b * Real.sqrt (radicand F) := by
  change ((a : ℝ) + b * Real.sqrt (radicand F)) +
    (((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt (radicand F)) * Real.sqrt 13 = _
  simp

def lower (F : Language) (s : State) : Number F :=
  if F = .original then
    if s.val = 2 then quadratic (-1/2) (1/28)
    else if s.val = 4 then quadratic (-24/53) (2/53)
    else quadratic (-29/53) (2/53)
  else
    if s.val = 2 then quadratic (-67/131) (1/262)
    else if s.val = 4 then quadratic (-228/503) (2/503)
    else if s.val = 5 then quadratic (-275/503) (2/503)
    else if s.val = 7 then quadratic (-64/131) (1/262)
    else quadratic (-1) (2/323)

def upper (F : Language) (s : State) : Number F :=
  if F = .original then
    if s.val = 1 then quadratic (-28/19) (2/19)
    else if s.val = 3 then quadratic (-29/19) (2/19)
    else quadratic (-1) (1/12)
  else
    if s.val = 1 then quadratic (-256/193) (2/193)
    else if s.val = 3 then quadratic (-275/181) (2/181)
    else if s.val = 6 then quadratic (-268/181) (2/181)
    else if s.val = 8 then quadratic (-323/193) (2/193)
    else quadratic (-1) (1/114)

def backgroundValue (F : Language) : Number F :=
  if F = .original then quadratic 0 (4/19) else quadratic 0 (4/181)

theorem background_original :
    eval (backgroundValue .original) = 4 * Real.sqrt 462 / 19 := by
  rw [backgroundValue,if_pos rfl,eval_quadratic]
  norm_num [radicand]
  ring

theorem background_extended :
    eval (backgroundValue .extended) = 4 * Real.sqrt 41667 / 181 := by
  rw [backgroundValue,if_neg (by decide),eval_quadratic]
  norm_num [radicand]
  ring

variable (F : Language)

noncomputable def low (s : State) := eval (lower F s)
noncomputable def high (s : State) := eval (upper F s)

def unitCheck (s : State) : Bool :=
  contains ⟨0,2/5⟩ (lower F s) && contains ⟨21/50,1⟩ (upper F s)

/-- Cross multiplication avoids a checked inverse on each transition. -/
def stepCheck (s : State) (a : ℕ) : Bool :=
  match step F s a with
  | none => true
  | some t =>
    le (mul (lower F s) (add (ofRat a) (upper F t))) (ofRat 1) &&
    le (ofRat 1) (mul (upper F s) (add (ofRat a) (lower F t)))

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem units_checked (s : State) : unitCheck F s = true := by
  have h : ∀ f : Language, ∀ i : State, unitCheck f i = true := by
    intro f
    cases f <;> decide +kernel
  exact h F s

theorem step_checked (s : State) (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 3) :
    stepCheck F s a = true := by
  have h : ∀ i : State, stepCheck F i 1 && stepCheck F i 2 && stepCheck F i 3 := by
    cases F <;> decide +kernel
  have hs := h s
  simp only [Bool.and_eq_true] at hs
  interval_cases a <;> tauto

theorem unit (s : State) : 0 ≤ low F s ∧ low F s < high F s ∧ high F s ≤ 1 := by
  have h := Bool.and_eq_true_iff.mp (units_checked F s)
  have hl := contains_sound _ _ h.1
  have hh := contains_sound _ _ h.2
  norm_num [QBounds.mem] at hl hh
  unfold low high
  exact ⟨hl.1,by linarith [hl.2,hh.1],hh.2⟩

theorem invariant (s : State) (a : PartialQuotient) (t : State) (ha : a.val ≤ 3)
    (hs : step F s a.val = some t) (x : ℝ) (hx : x ∈ Set.Icc (low F t) (high F t)) :
    1 / (a.val + x) ∈ Set.Icc (low F s) (high F s) := by
  have h := step_checked F s a.val a.property ha
  rw [stepCheck,hs] at h
  have hl := le_sound _ _ (Bool.and_eq_true_iff.mp h).1
  have hu := le_sound _ _ (Bool.and_eq_true_iff.mp h).2
  simp only [eval_mul,eval_add,eval_ofRat,Rat.cast_natCast,Rat.cast_one] at hl hu
  have hp : (0:ℝ) < a.val + x := by
    linarith [one_le_partialQuotient a, (unit F t).1,hx.1]
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hx.2 _) (unit F s).1).trans hl
  · apply (div_le_iff₀ hp).mpr
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_right hx.1 _)
      ((unit F s).1.trans (unit F s).2.1.le))

theorem value_mem (u : ℕ → PartialQuotient) (h : Legal F u)
    (n : ℕ) (hd : ∀ k, (u (n+k)).val ≤ 3) :
    value 0 (fun k => u (n+k)) ∈ Set.Icc (low F (stateAt F u n)) (high F (stateAt F u n)) := by
  exact CFInvariant.value_mem (low F) (high F)
    (fun s d t => d.val ≤ 3 ∧ step F s d.val = some t)
    (fun s => (unit F s).2.1.le) (fun s => (unit F s).1) (fun s => (unit F s).2.2)
    (fun s d t ht => invariant F s d t ht.1 ht.2)
    (fun k => stateAt F u (n+k)) (fun k => u (n+k))
    (fun k => ⟨hd k,transition_stateAt F u h (n+k)⟩)

end Spectrum
