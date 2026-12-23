import Spectrum.Greedy
import ClosedTable.Cylinders
import ClosedTable.Check

/-! The bounds used by the closed-table checker are the actual extrema
of K(w). This identifies relative intervals with those in the paper. -/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphMeaning (sign_of_parity tailMap_le_of_signed_difference)

variable {F : Language} {w : Word} {s : State}

theorem tail_endpoints (hw : afterWord F 0 w = some s) :
    IsLeast (tailSet F w) (Cylinders.lowerValue F w s) ∧
    IsGreatest (tailSet F w) (Cylinders.upperValue F w s) := by
  have att (b : Bool) : tailMap w (eval (Greedy.goal F (s,b))) ∈ tailSet F w := by
    obtain ⟨u,hu,hval⟩ := Greedy.realizes F w s hw b
    refine ⟨u,hu,?_⟩
    rw [value_zero_eq_tailMap_prefix u w.length,hu.1,hval]
  have hi : tailMap w (high F s) ∈ tailSet F w := att true
  have lo : tailMap w (low F s) ∈ tailSet F w := att false
  have hb : ∀ x ∈ tailSet F w, x ∈ Set.Icc (Cylinders.lowerValue F w s)
      (Cylinders.upperValue F w s) := by
    rintro _ ⟨u,hu,rfl⟩
    exact Cylinders.value_mem_hull (root := w) le_rfl
      ⟨hu,(beginsWith_iff_map_range _ _).mpr hu.1⟩ hw
  refine ⟨⟨?_,fun _ hx => (hb _ hx).1⟩,⟨?_,fun _ hx => (hb _ hx).2⟩⟩
  · unfold Cylinders.lowerValue
    rcases min_choice (tailMap w (low F s)) (tailMap w (high F s)) with h | h
    · rwa [h]
    · rwa [h]
  · unfold Cylinders.upperValue
    rcases max_choice (tailMap w (low F s)) (tailMap w (high F s)) with h | h
    · rwa [h]
    · rwa [h]

theorem first_last (hw : afterWord F 0 w = some s) (p : Bool)
    (hp : p = decide (w.length % 2 = 1)) :
    tailMap w (eval (first F s p)) = sInf (tailSet F w) ∧
    tailMap w (eval (last F s p)) = sSup (tailSet F w) := by
  have ht := tail_endpoints hw
  rw [ht.1.csInf_eq,ht.2.csSup_eq]
  have hb := unit F s
  have hs := sign_of_parity w p hp
  have hh := hb.1.trans hb.2.1.le
  cases p
  · simp only [first,last,Bool.false_eq_true,↓reduceIte] at hs ⊢
    have h := tailMap_le_of_signed_difference w hb.1 hh (by rw [hs]; linarith [hb.2.1])
    exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  · simp only [first,last,↓reduceIte] at hs ⊢
    have h := tailMap_le_of_signed_difference w hh hb.1 (by rw [hs]; linarith [hb.2.1])
    exact ⟨(min_eq_right h).symm, (max_eq_left h).symm⟩

/-- Relative position p in the convex hull of K(a)+K(b). -/
noncomputable def point (F : Language) (a b : Word) (p : ℝ) : ℝ :=
  let lo := sInf (tailSet F a)+sInf (tailSet F b)
  let hi := sSup (tailSet F a)+sSup (tailSet F b)
  lo+p*(hi-lo)

noncomputable def J (F : Language) (a b : Word) (p q : ℚ) :=
  Set.Icc (point F a b p) (point F a b q)

def edge (F : Language) (w : Word) (p : ℚ) : Option (Number F) := do
  let s ← afterWord F 0 w
  let lo ← cf (w.map Subtype.val) (first F s (decide (w.length % 2 = 1)))
  let hi ← cf (w.map Subtype.val) (last F s (decide (w.length % 2 = 1)))
  pure (add (mul (ofRat (1-p)) lo) (mul (ofRat p) hi))

theorem edge_eval (p : ℚ) (x : Number F) (h : edge F w p = some x) :
    eval x = (1-(p : ℝ))*sInf (tailSet F w)+p*sSup (tailSet F w) := by
  unfold edge at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lo,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi,hh,he⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at he
  subst x
  have hb := first_last hs _ rfl
  rw [eval_add,eval_mul,eval_mul,eval_ofRat,eval_ofRat,Rat.cast_sub,Rat.cast_one,
    cf_sound _ _ _ hl,cf_sound _ _ _ hh,hb.1,hb.2]

def shifted (F : Language) (n : Nat) (a b : Word) (p : ℚ) : Option (Number F) := do
  let l ← edge F a p
  let r ← edge F b p
  pure (add (add (ofRat n) l) r)

theorem shifted_eval {a b : Word} {p : ℚ} {n : Nat} {x : Number F}
    (h : shifted F n a b p = some x) : eval x = (n : ℝ)+point F a b p := by
  unfold shifted at h
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at he
  subst x
  rw [eval_add,eval_add,eval_ofRat,Rat.cast_natCast,edge_eval _ _ hl,edge_eval _ _ hr]
  unfold point
  ring

end ClosedTable
