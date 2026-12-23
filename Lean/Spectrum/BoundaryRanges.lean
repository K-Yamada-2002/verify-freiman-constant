import Spectrum.Background

/-! For a fixed boundary state we need the largest lower endpoint
and the smallest upper endpoint over compatible reverse histories.
The bounds below are checked against every possible next four digits
once for each language and state. -/
namespace Spectrum
open Berstein HallRay.ContinuedFraction ClosedTable.Exact

def boundaryRange (F : Language) (s : State) : State × State :=
  match F, s.val with
  | .original, 1 => (2,3)
  | .original, 2 => (4,1)
  | .original, 3 => (0,3)
  | .original, 4 => (4,0)
  | .original, _ => (4,3)
  | .extended, 1 => (7,8)
  | .extended, 2 => (4,6)
  | .extended, 3 => (5,8)
  | .extended, 4 => (4,0)
  | .extended, 5 => (4,3)
  | .extended, 6 => (2,8)
  | .extended, 7 => (4,1)
  | .extended, 8 => (0,8)
  | .extended, _ => (4,8)

def boundaryCase (F : Language) (s : State) : Test4 := fun a b c d =>
  if (afterWord F s [a,b,c,d]).isSome then
    let i := history F a.val b.val c.val d.val
    let r := boundaryRange F s
    le (lower F i) (lower F r.1) && le (upper F r.2) (upper F i)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem boundary_cases (F : Language) : ∀ s, all4 (boundaryCase F s) = true := by
  cases F <;> decide +kernel

theorem boundary_range (F : Language) (u : ℕ → PartialQuotient)
    (hu : Legal F u) (n : ℕ) (hd : ∀ k, (u (n+k)).val ≤ 3) :
    low F (inwardState F u n) ≤ low F (boundaryRange F (stateAt F u n)).1 ∧
    high F (boundaryRange F (stateAt F u n)).2 ≤ high F (inwardState F u n) := by
  have h := all4_sound _ (boundary_cases F (stateAt F u n)) _ _ _ _ (hd 0) (hd 1) (hd 2) (hd 3)
  simp only [boundaryCase,Nat.add_zero,afterWord_four F u hu,Option.isSome_some,if_true,
    Bool.and_eq_true] at h
  exact ⟨le_sound _ _ h.1,le_sound _ _ h.2⟩

end Spectrum
