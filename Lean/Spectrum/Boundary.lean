import Spectrum.BoundaryRanges
import Spectrum.Side

/-!
# Noncentral positions in the two infinite tails (§6.3)

At the core boundary place the inward value within δ of the interval
allowed by the next four digits. When advancing a position, their
reverse histories transition in the opposite direction. The Bellman
invariant and the nonexpansion of a single digit preserve this error.
This proves the boundary-excess estimate without enumerating any depth
of the infinite tail or requiring its projection onto the Cantor set.
-/
namespace Spectrum
open Berstein HallRay.ContinuedFraction ClosedTable.Exact Freiman.Spectral

variable (F : Language)

def Near (s : State) (x δ : ℝ) : Prop :=
  ∃ y ∈ Set.Icc (low F s) (high F s), |x - y| ≤ δ

theorem near_of_bounds {s : State} {x δ : ℝ} (hδ : 0 ≤ δ)
    (hl : low F s ≤ x+δ) (hu : x ≤ high F s+δ) : Near F s x δ := by
  have h := (unit F s).2.1.le
  by_cases h1 : x < low F s
  · exact ⟨low F s,⟨le_rfl,h⟩,by rw [abs_of_neg (by linarith)]; linarith⟩
  by_cases h2 : high F s < x
  · exact ⟨high F s,⟨h,le_rfl⟩,by rw [abs_of_pos (by linarith)]; linarith⟩
  exact ⟨x,⟨le_of_not_gt h1,le_of_not_gt h2⟩,by simpa⟩

theorem inward_step (u : ℕ → PartialQuotient) (hu : Legal F u) (k : ℕ) :
    step F (inwardState F u (k+1)) (u k).val = some (inwardState F u k) := by
  unfold inwardState
  rw [transition_history,if_neg]
  exact fun h => hu k h.reverse

variable (c : PartialQuotient)

theorem toward_step (u v : ℕ → PartialQuotient) (k : ℕ) :
    value 0 (towardDigits c u v (k+1)) =
      1 / ((u k).val + value 0 (towardDigits c u v k)) := by
  have he : (fun j => towardDigits c u v (k+1) (1+j)) = towardDigits c u v k := by
    funext j
    unfold towardDigits
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [value_zero_eq_tailMap_prefix _ 1,he]
  simp [List.range_succ,towardDigits]

theorem near_step (u v : ℕ → PartialQuotient) (hu : Legal F u)
    (k : ℕ) (hk : (u k).val ≤ 3) {δ : ℝ}
    (h : Near F (inwardState F u k) (value 0 (towardDigits c u v k)) δ) :
    Near F (inwardState F u (k+1)) (value 0 (towardDigits c u v (k+1))) δ := by
  obtain ⟨y,hy,he⟩ := h
  rw [toward_step]
  have hy' : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(unit F _).1.trans hy.1,hy.2.trans (unit F _).2.2⟩
  exact ⟨_,invariant F _ _ _ hk (inward_step F u hu k) _ hy,
    (abs_tailStep_sub_le _ (value_zero_mem_Icc _) hy').trans he⟩

theorem tail_bound (u v : ℕ → PartialQuotient) (hu : Legal F u) (n : ℕ)
    (hd : ∀ j, (u (n+j)).val ≤ 3) {δ : ℝ}
    (h : Near F (inwardState F u n) (value 0 (towardDigits c u v n)) δ) (k : ℕ) :
    sideValue c u v (n+k) ≤ eval (backgroundValue F) + δ := by
  have near : Near F (inwardState F u (n+k)) (value 0 (towardDigits c u v (n+k))) δ := by
    induction k with
    | zero => exact h
    | succ k ih => exact near_step F c u v hu _ (hd k) ih
  obtain ⟨y,hy,he⟩ := near
  apply one_sided F u hu _ (fun j => by simpa only [Nat.add_assoc] using hd (k+j))
  linarith [hy.2,(abs_le.mp he).2]

theorem toward_core (u v : ℕ → PartialQuotient) (k : ℕ) (other : Word)
    (hv : (List.range other.length).map v = other) :
    value 0 (towardDigits c u v k) =
      tailMap (((List.range k).map u).reverse ++ [c] ++ other)
        (value 0 (fun j => v (other.length+j))) := by
  rw [value_zero_eq_tailMap_prefix _ (k+1+other.length), toward_prefix c u v k other hv]
  congr 2
  funext j
  rw [show k+1+other.length+j = k+1+(other.length+j) by omega,toward_after]

def boundaryCheck (nearWord other : Word) (s t : State) (bound : Number F) : Bool :=
  let δ := sub bound (backgroundValue F)
  let r := boundaryRange F s
  onEnds F (nearWord.reverse ++ [c] ++ other) t fun x =>
    le (lower F r.1) (add x δ) && le x (add (upper F r.2) δ)

theorem boundary_sound (a b : Word) (s t : State) (bound : Number F)
    (hb : eval (backgroundValue F) ≤ eval bound)
    (hc : boundaryCheck F c a b s t bound = true)
    (u v : ℕ → PartialQuotient) (hu : Admissible F a u) (hv : Admissible F b v)
    (hus : stateAt F u a.length = s) (hvt : stateAt F v b.length = t) (k : ℕ) :
    sideValue c u v (a.length+k) ≤ eval bound := by
  subst s t
  have h := boundary_range F u hu.2.2 a.length hu.2.1
  have hy := value_mem F v hv.2.2 b.length hv.2.1
  unfold boundaryCheck at hc
  obtain ⟨⟨l,hl,hlo⟩,⟨r,hr,hhi⟩⟩ := ends F _ _ _ hc hy
  have xl := le_sound _ _ (Bool.and_eq_true_iff.mp hl).1
  have xr := le_sound _ _ (Bool.and_eq_true_iff.mp hr).2
  simp only [eval_add,eval_sub] at xl xr
  have near : Near F (inwardState F u a.length) (value 0 (towardDigits c u v a.length))
      (eval bound - eval (backgroundValue F)) := by
    rw [toward_core c u v _ _ hv.1,hu.1]
    apply near_of_bounds F (sub_nonneg.mpr hb)
    · exact h.1.trans (xl.trans (add_le_add_left hlo _))
    · exact hhi.trans (xr.trans (add_le_add_left h.2 _))
  have ht := tail_bound F c u v hu.2.2 a.length hu.2.1 near k
  linarith

end Spectrum
