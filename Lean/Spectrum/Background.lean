import Spectrum.Bounds

/-!
# Uniform background bound

Use the four digits beginning at the position of interest. Conditional on
this word, the inward tail depends only on the reverse history and the
outward remainder only on the forward history. No forbidden block can
cross both ends. This is the same extremal calculation as §6.3 with a
different cut, convenient also at the first digit after the fixed core.
-/

namespace Spectrum
open Berstein HallRay.ContinuedFraction ClosedTable.Exact

def digits : Word := [⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩]

theorem mem_digits (a : PartialQuotient) (h : a.val ≤ 3) : a ∈ digits := by
  rcases a with ⟨n,hn⟩
  change n ≤ 3 at h
  interval_cases n <;> simp [digits,Subtype.ext_iff]

abbrev Test4 := PartialQuotient → PartialQuotient → PartialQuotient → PartialQuotient → Bool

def all4 (test : Test4) : Bool :=
  digits.all fun a => digits.all fun b => digits.all fun c => digits.all fun d => test a b c d

theorem all4_sound (test : Test4) (h : all4 test = true) (a b c d : PartialQuotient)
    (ha : a.val ≤ 3) (hb : b.val ≤ 3) (hc : c.val ≤ 3) (hd : d.val ≤ 3) :
    test a b c d = true := by
  simp only [all4,List.all_eq_true] at h
  exact h a (mem_digits _ ha) b (mem_digits _ hb) c (mem_digits _ hc) d (mem_digits _ hd)

variable (F : Language)

/-- Evaluate on both endpoints, including the empty prefix. -/
def onEnds (w : Word) (s : State) (test : Number F → Bool) : Bool :=
  match cf (w.map Subtype.val) (lower F s),cf (w.map Subtype.val) (upper F s) with
  | some a,some b => test a && test b
  | _,_ => false

theorem ends (w : Word) (s : State) (test : Number F → Bool)
    (h : onEnds F w s test = true) {x : ℝ} (hx : x ∈ Set.Icc (low F s) (high F s)) :
    (∃ a, test a = true ∧ eval a ≤ tailMap w x) ∧
    (∃ b, test b = true ∧ tailMap w x ≤ eval b) := by
  have hm := tailMap_mem_uIcc (w := w) (unit F s).1 (unit F s).2.1.le (unit F s).2.2 hx
  unfold onEnds at h
  split at h
  next a b ha hb =>
    have hh := Bool.and_eq_true_iff.mp h
    unfold low high at hm
    rw [← cf_sound _ _ _ ha,← cf_sound _ _ _ hb] at hm
    rcases Set.mem_uIcc.mp hm with hp | hp
    · exact ⟨⟨a,hh.1,hp.1⟩,⟨b,hh.2,hp.2⟩⟩
    · exact ⟨⟨b,hh.2,hp.1⟩,⟨a,hh.1,hp.2⟩⟩
  · contradiction

def fourCheck : Test4 := fun a b c d =>
  onEnds F [b,c,d] (history F d.val c.val b.val a.val) fun r =>
    le (add (add (ofRat a.val) (upper F (history F a.val b.val c.val d.val))) r)
      (backgroundValue F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem four_checked : all4 (fourCheck F) = true := by
  cases F <;> decide +kernel

def inwardState (u : ℕ → PartialQuotient) (n : ℕ) : State :=
  history F (u n).val (u (n+1)).val (u (n+2)).val (u (n+3)).val

/-- A one-sided bound, allowing an additive error on the inward value. -/
theorem one_sided (u : ℕ → PartialQuotient) (hu : Legal F u)
    (n : ℕ) (hd : ∀ k, (u (n+k)).val ≤ 3)
    {x δ : ℝ} (hx : x ≤ high F (inwardState F u n) + δ) :
    (u n).val + x + value 0 (fun j => u (n+1+j)) ≤ eval (backgroundValue F) + δ := by
  have h := all4_sound _ (four_checked F) _ _ _ _ (hd 0) (hd 1) (hd 2) (hd 3)
  have hv := value_mem F u hu (n+4) (fun k => by simpa [Nat.add_assoc] using hd (4+k))
  rw [stateAt_four] at hv
  unfold fourCheck at h
  obtain ⟨r,hr,hout⟩ := (ends F _ _ _ h hv).2
  have bound := le_sound _ _ hr
  simp only [eval_add,eval_ofRat,Rat.cast_natCast,Nat.add_zero] at bound
  have he : value 0 (fun j => u (n+1+j)) =
      tailMap [u (n+1),u (n+2),u (n+3)] (value 0 (fun j => u (n+4+j))) := by
    rw [value_zero_eq_tailMap_prefix _ 3]
    simp [List.range_succ,← Nat.add_assoc]
  rw [he]
  unfold high inwardState at hx
  linarith

theorem background_bound : BackgroundBound F (eval (backgroundValue F)) := by
  intro z hz
  let u := fun n : ℕ => z n
  let v := fun n : ℕ => z (3-(n : ℤ))
  have hu : Legal F u := by
    intro n hn
    apply hz.2 n
    simpa only [u,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,BadAt] using hn
  have hv : Legal F v := by
    intro n hn
    apply hz.2 (3-(n : ℤ)-4)
    unfold BadAt
    convert hn.reverse using 1 <;> unfold v <;> exact congrArg (fun i => (z i).val) (by omega)
  have hleft := (value_mem F v hv 4 (fun _ => hz.1 _)).2
  have he : (fun k => v (4+k)) = leftDigits z 0 := by
    funext k
    unfold v leftDigits
    congr 1
    omega
  have hs : stateAt F v 4 = inwardState F u 0 := by
    rw [show 4 = 0 + 4 by rfl,stateAt_four]
    rfl
  rw [he,hs] at hleft
  have hr : (fun j => u (0+1+j)) = rightDigits z 0 := by
    funext j
    unfold u rightDigits
    congr 1
    omega
  have h := one_sided F u hu 0 (fun k => hz.1 _) (δ := 0)
    (by rw [add_zero]; exact hleft : value 0 (leftDigits z 0) ≤ _)
  rw [hr,add_zero] at h
  exact h

end Spectrum
