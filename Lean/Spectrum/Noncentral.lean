import Spectrum.Boundary
import Spectrum.Center

/-! Executable noncentral bounds for arbitrary roots in both languages. -/

namespace Spectrum
open Berstein HallRay.ContinuedFraction ClosedTable.Exact Freiman Freiman.Spectral

variable (F : Language)

def coreCheck (c : PartialQuotient) (a b : Word) (s t : State) (bound : Number F) (k : ℕ) : Bool :=
  match a[k]? with
  | none => false
  | some d =>
    onEnds F ((a.take k).reverse ++ [c] ++ b) t fun x =>
      onEnds F (a.drop (k+1)) s fun y =>
        le (add (add (ofRat d.val) x) y) bound

def sideCheck (c : PartialQuotient) (a b : Word) (s t : State) (bound : Number F) : Bool :=
  (List.range a.length).all (coreCheck F c a b s t bound) &&
    boundaryCheck F c a b s t bound

theorem side_sound (c : PartialQuotient) (a b : Word) (s t : State) (bound : Number F)
    (hb : eval (backgroundValue F) ≤ eval bound)
    (hc : sideCheck F c a b s t bound = true)
    (u v : ℕ → PartialQuotient) (hu : Admissible F a u) (hv : Admissible F b v)
    (hus : stateAt F u a.length = s) (hvt : stateAt F v b.length = t) (k : ℕ) :
    sideValue c u v k ≤ eval bound := by
  obtain ⟨hcore,hbdy⟩ := Bool.and_eq_true_iff.mp hc
  by_cases hk : k < a.length
  · subst s t
    have h := List.all_eq_true.mp hcore k (List.mem_range.mpr hk)
    have hlookup : a[k]? = some (u k) := by
      rw [List.getElem?_eq_getElem hk]
      exact congrArg some ((beginsWith_iff_map_range a u).mpr hu.1 ⟨k,hk⟩).symm
    simp only [coreCheck,hlookup] at h
    obtain ⟨x,hx,hxin⟩ := (ends F _ _ _ h (value_mem F v hv.2.2 b.length hv.2.1)).2
    obtain ⟨y,hy,hyout⟩ := (ends F _ _ _ hx (value_mem F u hu.2.2 a.length hu.2.1)).2
    have hm := le_sound _ _ hy
    simp only [eval_add,eval_ofRat,Rat.cast_natCast] at hm
    have he : (fun j => u (k+1+(a.length-(k+1)+j))) =
        (fun j => u (a.length+j)) := by funext j; congr 1; omega
    unfold sideValue
    rw [toward_core c u v k b hv.1,prefix_take a u hu.1 k hk.le,
      value_zero_eq_tailMap_prefix (fun j => u (k+1+j)) (a.length-(k+1)),prefix_drop a u hu.1 (k+1),he]
    exact (add_le_add (add_le_add_right hxin _) hyout).trans hm
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    exact boundary_sound F c a b s t bound hb hbdy u v hu hv hus hvt m

structure Certificate where
  left : Word
  right : Word
  center : PartialQuotient
  leftState : State
  rightState : State
  bound : Number F

variable {F}

def Certificate.check (p : Certificate F) : Bool :=
  decide (afterWord F 0 p.left = some p.leftState) &&
    decide (afterWord F 0 p.right = some p.rightState) &&
    le (backgroundValue F) p.bound &&
    sideCheck F p.center p.left p.right p.leftState p.rightState p.bound &&
    sideCheck F p.center p.right p.left p.rightState p.leftState p.bound

theorem admissible_state {a : Word} {u : ℕ → PartialQuotient}
    (hu : Admissible F a u) {s : State} (hs : afterWord F 0 a = some s) :
    stateAt F u a.length = s := by
  have h := afterWord_eq_stateAt F u hu.2.2 a.length
  rw [hu.1,hs] at h
  exact (Option.some.inj h).symm

theorem Certificate.background {p : Certificate F} (h : p.check = true) :
    eval (backgroundValue F) ≤ eval p.bound := by
  simp only [check,Bool.and_eq_true] at h
  exact le_sound _ _ h.1.1.2

theorem Certificate.noncentral {p : Certificate F} (h : p.check = true)
    (l r : ℕ → PartialQuotient) (hl : Admissible F p.left l) (hr : Admissible F p.right r)
    (n : ℤ) (hn : n ≠ 0) : localValue (glueAt p.center l r) n ≤ eval p.bound := by
  have hb := Certificate.background h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hsl,hsr⟩,_⟩,hcl⟩,hcr⟩
  have hls := Spectrum.admissible_state hl hsl
  have hrs := Spectrum.admissible_state hr hsr
  by_cases hpos : 0 < n
  · rw [show n = ((n-1).toNat : ℤ)+1 by omega,localValue_pos]
    exact Spectrum.side_sound F _ _ _ _ _ _ hb hcr r l hr hl hrs hls _
  · rw [show n = -((-n-1).toNat : ℤ)-1 by omega,localValue_neg]
    exact Spectrum.side_sound F _ _ _ _ _ _ hb hcl l r hl hr hls hrs _

theorem Certificate.centered {p : Certificate F} (h : p.check = true)
    (l r : ℕ → PartialQuotient) (hl : Admissible F p.left l) (hr : Admissible F p.right r)
    {x : ℝ} (hbound : eval p.bound ≤ x)
    (hc : (p.center.val : ℝ) + value 0 l + value 0 r = x) :
    Centered F (glueAt p.center l r) x := by
  apply centered_of_sides (a := p.left) (b := p.right)
  · rwa [leftDigits_glueAt]
  · rwa [rightDigits_glueAt]
  · rwa [localValue_glueAt_zero]
  · exact fun i hi => (Certificate.noncentral h l r hl hr i hi).trans hbound

end Spectrum
