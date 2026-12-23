import Berstein.Markov

/-!
# The finite Lagrange spectrum in Perron's presentation

We use the same bi-infinite sequences and local values as the Markov
formalization. Eventual boundedness prevents the real-valued limsup
convention for unbounded sequences from introducing spurious values.
-/

namespace Spectrum
open Berstein HallRay.ContinuedFraction Filter

noncomputable def lagrangeValue (z : BiSequence) : ℝ :=
  limsup (fun n : ℕ => localValue z n) atTop

def lagrangeSpectrum : Set ℝ :=
  {x | ∃ z : BiSequence, IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => localValue z n) ∧
    x = lagrangeValue z}

/-- The two languages of §3.1. -/
inductive Language where
  | original
  | extended
  deriving DecidableEq, Repr, Inhabited

/-- The forbidden blocks are palindromes, and none contains a 2. -/
def Bad (F : Language) (a b c d e : ℕ) : Prop :=
  (a = 3 ∧ b = 1 ∧ c = 3 ∧ d = 1 ∧ e = 3) ∨
  (F = .extended ∧ a = 1 ∧ b = 3 ∧ c = 1 ∧ d = 3 ∧ e = 1)

instance (F : Language) (a b c d e : ℕ) : Decidable (Bad F a b c d e) := by
  unfold Bad
  infer_instance

theorem Bad.reverse {F : Language} {a b c d e : ℕ} (h : Bad F a b c d e) :
    Bad F e d c b a := by
  unfold Bad at *
  tauto

theorem Bad.no_two {F : Language} {a b c d e : ℕ} (h : Bad F a b c d e) :
    a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 ∧ e ≠ 2 := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl,rfl,rfl⟩ <;> decide

def Legal (F : Language) (u : ℕ → PartialQuotient) : Prop :=
  ∀ n, ¬ Bad F (u n).val (u (n+1)).val (u (n+2)).val (u (n+3)).val (u (n+4)).val

def Admissible (F : Language) (w : Word) (u : ℕ → PartialQuotient) : Prop :=
  (List.range w.length).map u = w ∧ (∀ n, (u (w.length+n)).val ≤ 3) ∧ Legal F u

def BadAt (F : Language) (z : BiSequence) (i : ℤ) : Prop :=
  Bad F (z i).val (z (i+1)).val (z (i+2)).val (z (i+3)).val (z (i+4)).val

def Background (F : Language) (z : BiSequence) : Prop :=
  (∀ i, (z i).val ≤ 3) ∧ ∀ i, ¬ BadAt F z i

def BackgroundBound (F : Language) (B : ℝ) : Prop :=
  ∀ z, Background F z → localValue z 0 ≤ B

/-- Retain the realizing sequence, including the two legal sides of
the central block. Membership in M on its own does not give this. -/
structure Centered (F : Language) (z : BiSequence) (x : ℝ) : Prop where
  center : localValue z 0 = x
  dominant : ∀ i, localValue z i ≤ x
  tails : ∃ N : ℕ, ∀ i : ℤ, i < -(N : ℤ) ∨ (N : ℤ) < i → (z i).val ≤ 3
  legal : ∀ i : ℤ, i+4 < 0 ∨ 0 < i → ¬ BadAt F z i

theorem Centered.markov {F : Language} {z : BiSequence} {x : ℝ} (h : Centered F z x) :
    x ∈ markovSpectrum := by
  rw [← h.center]
  exact mem_markovSpectrum_of_dominant z 0 (fun i => (h.dominant i).trans_eq h.center.symm)

end Spectrum
