import Spectrum.Bounds
import Freiman.Setup
import Berstein.ScaleShrink
import HallRay.ContinuedFraction.PrefixGrowth

/-! Nested cylinders for both languages and arbitrary fixed pairs of words. -/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum
open Freiman (Setup)

abbrev Stream := ℕ → PartialQuotient

def tailSet (F : Language) (word : Word) : Set ℝ :=
  {x | ∃ u, Admissible F word u ∧ x = value 0 u}

namespace Cylinders
variable {F : Language}

def cylinder (F : Language) (root word : Word) : Set Stream :=
  {u | Admissible F root u ∧ BeginsWith word u}

theorem closed (F : Language) (root word : Word) : IsClosed (cylinder F root word) := by
  have hopen (i d : ℕ) : IsOpen {u : Stream | (u i).1 = d} := by
    have hc : Continuous (fun u : Stream => (u i).1) :=
      continuous_subtype_val.comp (continuous_apply i)
    change IsOpen ((fun u : Stream => (u i).1) ⁻¹' {d})
    exact (isOpen_discrete {d}).preimage hc
  have hlegal : IsClosed {u : Stream | Legal F u} := by
    simp only [Legal,Set.setOf_forall]
    apply isClosed_iInter
    intro n
    have ho : IsOpen {u : Stream | F = Language.extended} := by
      cases F <;> simp
    exact (((hopen n 3).inter ((hopen (n+1) 1).inter ((hopen (n+2) 3).inter
      ((hopen (n+3) 1).inter (hopen (n+4) 3))))).union
      (ho.inter ((hopen n 1).inter ((hopen (n+1) 3).inter ((hopen (n+2) 1).inter
      ((hopen (n+3) 3).inter (hopen (n+4) 1))))))).isClosed_compl
  have heq : cylinder F root word = {u | BeginsWith root u} ∩
      ({u | TailIn root {a | a.val ≤ 3} u} ∩ {u | Legal F u}) ∩ {u | BeginsWith word u} := by
    ext u
    simp [cylinder,Admissible,TailIn,beginsWith_iff_map_range]
  rw [heq]
  exact ((isClosed_beginsWith root).inter ((isClosed_tailIn root _).inter hlegal)).inter
    (isClosed_beginsWith word)

theorem compact (F : Language) (root word : Word) (B : ℕ) (hB : 3 ≤ B)
    (hroot : ∀ a ∈ root, a.val ≤ B) : IsCompact (cylinder F root word) := by
  apply (isCompact_admissibleTail root B hB hroot).of_isClosed_subset (closed F _ _)
  intro u hu
  exact ⟨hu.1.1,hu.1.2.1,fun n bad => hu.1.2.2 n (.inl bad)⟩

theorem nested (root word extension : Word) :
    cylinder F root (word ++ extension) ⊆ cylinder F root word :=
  fun _ h => ⟨h.1,beginsWith_append_subset word extension h.2⟩

theorem value_mem_hull {root word : Word} {u : Stream} {s : State}
    (hlen : root.length ≤ word.length) (hu : u ∈ cylinder F root word)
    (hstate : afterWord F 0 word = some s) :
    value 0 u ∈ Set.uIcc (tailMap word (low F s)) (tailMap word (high F s)) := by
  have hp := (beginsWith_iff_map_range _ _).mp hu.2
  have hs := afterWord_eq_stateAt F u hu.1.2.2 word.length
  rw [hp,hstate] at hs
  have hd (n : ℕ) : (u (word.length+n)).val ≤ 3 := by
    have h := hu.1.2.1 (word.length-root.length+n)
    rwa [show root.length+(word.length-root.length+n) = word.length+n by omega] at h
  have hv := value_mem F u hu.1.2.2 word.length hd
  rw [← Option.some.inj hs] at hv
  rw [value_zero_eq_tailMap_prefix u word.length,hp]
  exact tailMap_mem_uIcc (unit F s).1 (unit F s).2.1.le (unit F s).2.2 hv

variable [Setup]

structure LegalPair (F : Language) where
  leftExtension : Word
  rightExtension : Word
  leftDigits : ∀ a ∈ leftExtension, a.val ≤ 3
  rightDigits : ∀ a ∈ rightExtension, a.val ≤ 3
  leftState : State
  rightState : State
  leftLegal : afterWord F 0 (Setup.left ++ leftExtension) = some leftState
  rightLegal : afterWord F 0 (Setup.right ++ rightExtension) = some rightState
  leftAnchor : ℝ
  rightAnchor : ℝ
  leftAnchor_mem : leftAnchor ∈ Set.Icc (0 : ℝ) 1
  rightAnchor_mem : rightAnchor ∈ Set.Icc (0 : ℝ) 1

abbrev LegalPair.leftWord (s : LegalPair F) : Word := Setup.left ++ s.leftExtension
abbrev LegalPair.rightWord (s : LegalPair F) : Word := Setup.right ++ s.rightExtension

def space (s : LegalPair F) : Set (Stream × Stream) :=
  cylinder F Setup.left s.leftWord ×ˢ cylinder F Setup.right s.rightWord

noncomputable def totalValue (u : Stream × Stream) : ℝ := Setup.center + value 0 u.1 + value 0 u.2

noncomputable def lowerValue (F : Language) (w : Word) (s : State) : ℝ :=
  min (tailMap w (low F s)) (tailMap w (high F s))
noncomputable def upperValue (F : Language) (w : Word) (s : State) : ℝ :=
  max (tailMap w (low F s)) (tailMap w (high F s))
noncomputable def sumHull (s : LegalPair F) : Set ℝ :=
  Set.Icc (Setup.center + lowerValue F s.leftWord s.leftState + lowerValue F s.rightWord s.rightState)
    (Setup.center + upperValue F s.leftWord s.leftState + upperValue F s.rightWord s.rightState)
noncomputable def error (s : LegalPair F) : ℝ :=
  4 * (Normalization.scale s.leftWord s.leftAnchor +
    Normalization.scale s.rightWord s.rightAnchor)

theorem space_nonempty (s : LegalPair F) : (space s).Nonempty :=
  Set.Nonempty.prod (Spectrum.nonempty_admissible_extension F _ _ s.leftDigits (by rw [s.leftLegal]; simp))
    (Spectrum.nonempty_admissible_extension F _ _ s.rightDigits (by rw [s.rightLegal]; simp))

theorem space_compact (s : LegalPair F) : IsCompact (space s) := by
  exact IsCompact.prod (compact F _ _ 4 (by decide) Setup.left_bound)
    (compact F _ _ 4 (by decide) Setup.right_bound)

theorem space_closed (s : LegalPair F) : IsClosed (space s) :=
  (closed F _ _).prod (closed F _ _)

def Extends (s t : LegalPair F) : Prop :=
  ∃ l r : Word, t.leftExtension = s.leftExtension ++ l ∧
    t.rightExtension = s.rightExtension ++ r ∧ 0 < l.length + r.length

theorem space_nested {s t : LegalPair F} (h : Extends s t) : space t ⊆ space s := by
  obtain ⟨l,r,hl,hr,_⟩ := h
  intro u hu
  have hleft : t.leftWord = s.leftWord ++ l := by simp only [LegalPair.leftWord, hl, List.append_assoc]
  have hright : t.rightWord = s.rightWord ++ r := by simp only [LegalPair.rightWord, hr, List.append_assoc]
  exact ⟨nested _ _ l (hleft ▸ hu.1), nested _ _ r (hright ▸ hu.2)⟩

omit [Setup] in
theorem hull_width (w : Word) (s : State) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    upperValue F w s - lowerValue F w s ≤ 4 * Normalization.scale w a := by
  have hb := unit F s
  have h := tailMap_width_le_four_scale w ha
    ⟨hb.1,hb.2.1.le.trans hb.2.2⟩ ⟨hb.1.trans hb.2.1.le,hb.2.2⟩
  simpa only [upperValue, lowerValue, max_sub_min_eq_abs, abs_sub_comm] using h

theorem approximation (s : LegalPair F) {t : ℝ} (ht : t ∈ sumHull s)
    {u : Stream × Stream} (hu : u ∈ space s) : |totalValue u-t| ≤ error s := by
  have hl := value_mem_hull (by simp [LegalPair.leftWord]) hu.1 s.leftLegal
  have hr := value_mem_hull (by simp [LegalPair.rightWord]) hu.2 s.rightLegal
  have hl' : value 0 u.1 ∈ Set.Icc (lowerValue F s.leftWord s.leftState)
      (upperValue F s.leftWord s.leftState) := hl
  have hr' : value 0 u.2 ∈ Set.Icc (lowerValue F s.rightWord s.rightState)
      (upperValue F s.rightWord s.rightState) := hr
  have ht' : t-Setup.center ∈ Set.Icc
      (lowerValue F s.leftWord s.leftState + lowerValue F s.rightWord s.rightState)
      (upperValue F s.leftWord s.leftState + upperValue F s.rightWord s.rightState) := by
    constructor <;> linarith [ht.1,ht.2]
  have h := sum_hull_error_bound hl' hr' ht'
  have hleft := hull_width (F := F) s.leftWord s.leftState s.leftAnchor_mem
  have hright := hull_width (F := F) s.rightWord s.rightState s.rightAnchor_mem
  have heq : totalValue u-t = (value 0 u.1+value 0 u.2)-(t-Setup.center) := by unfold totalValue; ring
  rw [heq]
  unfold error
  linarith

theorem realizes_mem_sum {s : LegalPair F} {u : Stream × Stream} (hu : u ∈ space s) :
    ∃ x ∈ tailSet F Setup.left, ∃ y ∈ tailSet F Setup.right,
      totalValue u = Setup.center+x+y :=
  ⟨value 0 u.1, ⟨u.1,hu.1.1,rfl⟩, value 0 u.2, ⟨u.2,hu.2.1,rfl⟩, rfl⟩

noncomputable def denominator (w : Word) (a : ℝ) : ℝ :=
  (mobiusCoeffs w).C + (mobiusCoeffs w).D * a

omit [Setup] in
theorem denominator_pos (w : Word) {a : ℝ} (ha : 0 ≤ a) : 0 < denominator w a := by
  have hc : (0 : ℝ) < (mobiusCoeffs w).C := by exact_mod_cast mobius_C_pos w
  have hd : (0 : ℝ) ≤ (mobiusCoeffs w).D := by positivity
  dsimp [denominator]
  positivity

omit [Setup] in
theorem denominator_ge_C (w : Word) {a : ℝ} (ha : 0 ≤ a) :
    ((mobiusCoeffs w).C : ℝ) ≤ denominator w a := by
  have hd : (0 : ℝ) ≤ (mobiusCoeffs w).D := by positivity
  dsimp [denominator]
  nlinarith

theorem path_denominators_grow (path : ℕ → LegalPair F)
    (hnext : ∀ n, Extends (path n) (path (n+1))) :
    Filter.Tendsto (fun n => denominator (path n).leftWord (path n).leftAnchor +
      denominator (path n).rightWord (path n).rightAnchor) Filter.atTop Filter.atTop := by
  have hstep (n : ℕ) :
      (mobiusCoeffs (path n).leftWord).C + (mobiusCoeffs (path n).rightWord).C + 1 ≤
      (mobiusCoeffs (path (n+1)).leftWord).C + (mobiusCoeffs (path (n+1)).rightWord).C := by
    obtain ⟨l,r,hl,hr,hproper⟩ := hnext n
    have hleft : (path (n+1)).leftWord = (path n).leftWord ++ l := by
      simp only [LegalPair.leftWord, hl, List.append_assoc]
    have hright : (path (n+1)).rightWord = (path n).rightWord ++ r := by
      simp only [LegalPair.rightWord, hr, List.append_assoc]
    rw [hleft,hright]
    apply mobius_C_pair_append_step
    · exact List.append_ne_nil_of_left_ne_nil Setup.left_nonempty _
    · exact List.append_ne_nil_of_left_ne_nil Setup.right_nonempty _
    · by_contra h
      push Not at h
      rcases h with ⟨rfl,rfl⟩
      simp at hproper
  have hn (n : ℕ) : n ≤ (mobiusCoeffs (path n).leftWord).C +
      (mobiusCoeffs (path n).rightWord).C := by
    induction n with
    | zero => omega
    | succ n ih => have h := hstep n; omega
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := exists_nat_ge b
  filter_upwards [Filter.eventually_ge_atTop N] with n hNn
  have hnc : (n : ℝ) ≤ (mobiusCoeffs (path n).leftWord).C +
      (mobiusCoeffs (path n).rightWord).C := by exact_mod_cast hn n
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hl := denominator_ge_C (path n).leftWord (path n).leftAnchor_mem.1
  have hr := denominator_ge_C (path n).rightWord (path n).rightAnchor_mem.1
  linarith

/-- Construct all analytic fields of the closed-cover argument from actual
legal prefixes, strict extension, and the graph's fixed scale-ratio range. -/
noncomputable def closedCover {Index : Type*} (pairs : Index → LegalPair F)
    (target : Index → Set ℝ) (next : Index → Index → Prop)
    (htarget : ∀ i, target i ⊆ sumHull (pairs i))
    (hextends : ∀ i j, next i j → Extends (pairs i) (pairs j))
    (hcovers : ∀ i t, t ∈ target i → ∃ j, next i j ∧ t ∈ target j)
    (K : ℝ) (hK : 0 < K)
    (hbalance : ∀ i, 1/K^2 ≤
      (denominator (pairs i).leftWord (pairs i).leftAnchor)^2 /
        (denominator (pairs i).rightWord (pairs i).rightAnchor)^2 ∧
      (denominator (pairs i).leftWord (pairs i).leftAnchor)^2 /
        (denominator (pairs i).rightWord (pairs i).rightAnchor)^2 ≤ K^2) :
    ClosedCoverSystem Index (Stream × Stream) where
  cylinder i := space (pairs i)
  target := target
  next := next
  value := totalValue
  error i := error (pairs i)
  nonempty i := space_nonempty (pairs i)
  compact i := space_compact (pairs i)
  closed i := space_closed (pairs i)
  nested h := space_nested (hextends _ _ h)
  covers := hcovers
  error_bound i t ht u hu := approximation (pairs i) (htarget i ht) hu
  shrinks path hpath ε hε := by
    obtain ⟨n,hn⟩ := paired_scales_shrink
      (fun n => denominator (pairs (path n)).leftWord (pairs (path n)).leftAnchor)
      (fun n => denominator (pairs (path n)).rightWord (pairs (path n)).rightAnchor) K
      (fun n => denominator_pos _ (pairs (path n)).leftAnchor_mem.1)
      (fun n => denominator_pos _ (pairs (path n)).rightAnchor_mem.1) hK
      (fun n => (hbalance (path n)).1) (fun n => (hbalance (path n)).2)
      (path_denominators_grow (fun n => pairs (path n))
        (fun n => hextends _ _ (hpath n))) hε
    exact ⟨n,hn⟩

end Cylinders
end ClosedTable
