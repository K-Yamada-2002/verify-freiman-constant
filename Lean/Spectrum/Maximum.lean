import Spectrum.Greedy
import Spectrum.Background

/-! Exact attainment of the background values in §6.3. We use
the maximizing word 31312 and cut its two tails at 3121. -/
namespace Spectrum
open Berstein HallRay.ContinuedFraction ClosedTable.Exact

namespace Maximum

def one : PartialQuotient := ⟨1,by decide⟩
def two : PartialQuotient := ⟨2,by decide⟩
def three : PartialQuotient := ⟨3,by decide⟩
def forward : Word := [three,one,two,one]
def backward : Word := [one,two,one,three]
def rs (F : Language) : State := if F = .original then 0 else 5
def ls (F : Language) : State := if F = .original then 1 else 6

def join (u v : ℕ → PartialQuotient) (i : ℤ) :=
  if i < 0 then v (3-i).toNat else u i.toNat

theorem joined (u v : ℕ → PartialQuotient) (i : ℕ) : join u v i = u i := by
  simp [join]

variable {F : Language} {u v : ℕ → PartialQuotient}

theorem fronts (hu : Admissible F forward u) :
    u 0 = three ∧ u 1 = one ∧ u 2 = two ∧ u 3 = one := by
  have h := hu.1
  simpa [forward,List.range_succ] using h

theorem backs (hv : Admissible F backward v) :
    v 0 = one ∧ v 1 = two ∧ v 2 = one ∧ v 3 = three := by
  have h := hv.1
  simpa [backward,List.range_succ] using h

theorem joined_rev (hu : Admissible F forward u) (hv : Admissible F backward v) (i : ℕ) :
    join u v (3-(i : ℤ)) = v i := by
  by_cases hi : 3 < i
  · rw [join,if_pos (by omega),sub_sub_cancel,Int.toNat_natCast]
  · obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := fronts hu
    obtain ⟨hv₀,hv₁,hv₂,hv₃⟩ := backs hv
    have h : i ≤ 3 := by omega
    interval_cases i
    · exact hu₃.trans hv₀.symm
    · exact hu₂.trans hv₁.symm
    · exact hu₁.trans hv₂.symm
    · exact hu₀.trans hv₃.symm

theorem admissible_digits {w : Word} {a : ℕ → PartialQuotient}
    (h : Admissible F w a) (hd : ∀ d ∈ w, d.val ≤ 3) (n : ℕ) : (a n).val ≤ 3 := by
  by_cases hn : n < w.length
  · have hm : a n ∈ (List.range w.length).map a :=
      List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩
    rw [h.1] at hm
    exact hd _ hm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    exact h.2.1 k

theorem legal (hu : Admissible F forward u) (hv : Admissible F backward v) :
    Background F (join u v) := by
  constructor
  · intro i
    unfold join
    split
    · exact admissible_digits hv (by simp [backward,one,two,three]; decide) _
    · exact admissible_digits hu (by simp [forward,one,two,three]; decide) _
  · intro i hb
    by_cases hi : 0 ≤ i
    · apply hu.2.2 i.toNat
      unfold BadAt at hb
      simp only [← joined u v, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.toNat_of_nonneg hi]
      exact hb
    · apply hv.2.2 (-1-i).toNat
      unfold BadAt at hb
      rw [← joined_rev hu hv,← joined_rev hu hv,← joined_rev hu hv,← joined_rev hu hv,
        ← joined_rev hu hv]
      convert hb.reverse using 1 <;> exact congrArg (fun n => (join u v n).val) (by omega)

theorem identity (F : Language) :
    3 + high F (ls F) + tailMap [one,two,one] (low F (rs F)) = eval (backgroundValue F) := by
  have h : cf (([one,two,one] : Word).map Subtype.val) (lower F (rs F)) =
      some (sub (backgroundValue F) (add (ofRat 3) (upper F (ls F)))) := by
    cases F <;> decide +kernel
  have he := cf_sound [one,two,one] _ _ h
  rw [eval_sub,eval_add,eval_ofRat,Rat.cast_ofNat] at he
  unfold low high
  linarith

theorem attained (F : Language) :
    ∃ z, Background F z ∧ localValue z 0 = eval (backgroundValue F) := by
  obtain ⟨u,hu,hr⟩ := Greedy.realizes F forward (rs F) (by cases F <;> decide) false
  obtain ⟨v,hv,hl⟩ := Greedy.realizes F backward (ls F) (by cases F <;> decide) true
  refine ⟨join u v,legal hu hv,?_⟩
  have hleft : leftDigits (join u v) 0 = fun k => v (backward.length+k) := by
    funext k
    rw [← joined_rev hu hv]
    unfold leftDigits
    have : backward.length = 4 := rfl
    congr 1
    omega
  have hright : rightDigits (join u v) 0 = fun k => u (1+k) := by
    funext k
    rw [← joined u v]
    unfold rightDigits
    congr 1
    omega
  obtain ⟨h₀,h₁,h₂,h₃⟩ := fronts hu
  have he : value 0 (fun k => u (1+k)) =
      tailMap [one,two,one] (value 0 (fun k => u (forward.length+k))) := by
    rw [value_zero_eq_tailMap_prefix _ 3]
    simp [List.range_succ,h₁,h₂,h₃,forward,← Nat.add_assoc]
  rw [localValue,hleft,hright,he,hr,hl,show join u v 0 = three from h₀]
  exact identity F

end Maximum

theorem background_maximum (F : Language) :
    IsGreatest {x | ∃ z, Background F z ∧ localValue z 0 = x} (eval (backgroundValue F)) := by
  refine ⟨Maximum.attained F,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact background_bound F z hz

theorem background_original_maximum :
    IsGreatest {x | ∃ z, Background .original z ∧ localValue z 0 = x} (4*Real.sqrt 462/19) := by
  rw [← background_original]
  exact background_maximum _

theorem background_extended_maximum :
    IsGreatest {x | ∃ z, Background .extended z ∧ localValue z 0 = x} (4*Real.sqrt 41667/181) := by
  rw [← background_extended]
  exact background_maximum _

end Spectrum
