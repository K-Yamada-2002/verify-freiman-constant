import Intervals.Row
import Berstein.Constants

/-!
# Hall's ray and the two intervals below it

The two public hypotheses are Boolean evaluations. The proof of the
half-line uses precisely Appendix A, independently of the longer segment
test in the distribution. All decimal constants are interpreted exactly.
-/
namespace Intervals
open Berstein Spectrum ClosedTable ClosedTable.Exact
open Spectrum.Language (original extended)

noncomputable def I₁ : Set ℝ := Set.Icc (452173315/100000000) (452762938/100000000)
noncomputable def I₂ : Set ℝ := Set.Icc (451104888/100000000) (452/100)

def cF : Number original := quadratic (2221564096/491993569) (283748/491993569)

theorem eval_cF : eval cF = freimanConstant := by
  rw [cF,eval_quadratic]
  norm_num [freimanConstant,radicand]
  ring

theorem cF_bounds : (45278/10000 : ℝ) ≤ freimanConstant ∧ freimanConstant ≤ 4528/1000 := by
  have hl : le (ofRat (45278/10000)) cF = true := by decide +kernel
  have hh : le cF (ofRat (4528/1000)) = true := by decide +kernel
  have hl' := le_sound _ _ hl
  have hh' := le_sound _ _ hh
  rw [eval_ofRat,eval_cF] at hl' hh'
  norm_num at hl' hh' ⊢
  exact ⟨hl',hh'⟩

theorem background_lt_cF : eval (backgroundValue original) < freimanConstant := by
  have h : le (backgroundValue original) (ofRat (4526/1000)) = true := by decide +kernel
  have hb := le_sound _ _ h
  rw [eval_ofRat] at hb
  norm_num at hb
  linarith [cF_bounds.1]

/-- The 54 IDs in Appendix A, using the one-based convention of the paper. -/
def appendixA (rows : List (Row original)) : List (Row original) :=
  ((rows.zipIdx 1).filter (fun p =>
    decide (p.2 ≤ 60) && !([13,19,21,22,24,25].contains p.2))).map Prod.fst

theorem appendixA_subset (rows : List (Row original)) : appendixA rows ⊆ rows := by
  intro r hr
  obtain ⟨⟨s,i⟩,hs,he⟩ := List.mem_map.mp hr
  subst r
  exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp
    (List.mem_filter.mp hs).1).2

def rayChain (rows : List (Row original)) : Bool :=
  decide (rows.length = 54) && chain cF (ofRat (5528909437/1000000000)) rows

def rayCheck (f : Family original) (cells : Cells) : Bool :=
  f.check cells && rayChain f.rows

/-- A supplementary finite-segment test using all 85 initial rows. -/
def segmentChain (rows : List (Row original)) : Bool :=
  decide (rows.length = 85) && chain cF (ofRat 6) rows

def segmentCheck (f : Family original) (cells : Cells) : Bool :=
  f.check cells && segmentChain f.rows

theorem ray_segment (f : Family original) (cells : Cells) (h : segmentCheck f cells = true) :
    Set.Icc freimanConstant 6 ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  simp only [segmentCheck,segmentChain,Bool.and_eq_true] at h
  intro x hx
  exact (chain_sound (Family.sound h.1) h.2.2 (x := x) (by
    rw [eval_cF,eval_ofRat,Rat.cast_ofNat]
    exact hx)).2

/-- Theorem 1.1(i) in the paper's Perron representation. -/
theorem hall_ray (f : Family original) (cells : Cells) (h : rayCheck f cells = true) :
    Set.Ici freimanConstant ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  simp only [rayCheck,rayChain,Bool.and_eq_true] at h
  have hs := Family.sound h.1
  apply ray_of_unit (background_bound original) background_lt_cF.le
  intro x hx
  exact (chain_sound hs h.2.2 (x := x) (by
    rw [eval_cF,eval_ofRat]
    refine ⟨hx.1,?_⟩
    norm_num
    linarith [hx.2,cF_bounds.2])).1

/-- The full distribution can share its row evaluations with the
54-row proof, without assuming any additional rows in `hall_ray`. -/
theorem hall_ray_of_full (f : Family original) (cells : Cells) (h : f.check cells = true)
    (hc : rayChain (appendixA f.rows) = true) :
    Set.Ici freimanConstant ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  apply hall_ray {f with rows := appendixA f.rows} cells
  obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ht,?_⟩,hc⟩
  exact List.all_eq_true.mpr (fun r hm => List.all_eq_true.mp hr r (appendixA_subset f.rows hm))

/-- Three chains of 14, 7 and 3 rows, with the end values displayed
in the proof of Theorem 1.2. -/
def originalChain (rows : List (Row original)) : Bool :=
  decide (rows.length = 14) &&
  chain (ofRat (4525091633728/10^12)) (ofRat (4527629382710/10^12)) rows

def extendedChains (rows : List (Row extended)) : Bool :=
  decide (rows.length = 10) &&
  chain (ofRat (4521733145793/10^12)) (ofRat (4525320239575/10^12)) (rows.take 7) &&
  chain (ofRat (4511048877943/10^12)) (ofRat (4520265261347/10^12)) (rows.drop 7)

def belowCheck (a : Family original) (b : Family extended) (ca cb : Cells) : Bool :=
  a.check ca && originalChain a.rows && b.check cb && extendedChains b.rows

private theorem rational_chain {F : Language} {lo hi : ℚ} {rows : List (Row F)}
    (hs : ∀ r ∈ rows, r.Sound) (hc : chain (ofRat lo) (ofRat hi) rows = true) :
    Set.Icc (lo : ℝ) (hi : ℝ) ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  intro x hx
  exact (chain_sound hs hc (x := x) (by rwa [eval_ofRat,eval_ofRat])).2

/-- Theorem 1.2. The overlap point 4.5252 joins the two languages. -/
theorem below_hall_ray (a : Family original) (b : Family extended) (ca cb : Cells)
    (h : belowCheck a b ca cb = true) :
    I₁ ∪ I₂ ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  simp only [belowCheck,originalChain,extendedChains,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨ha,_,h₁⟩,hb⟩,⟨_,h₂⟩,h₃⟩
  have hs := Family.sound hb
  have hfirst := rational_chain (Family.sound ha) h₁
  have hmiddle := rational_chain (fun r hr => hs r (List.mem_of_mem_take hr)) h₂
  have hlast := rational_chain (fun r hr => hs r (List.mem_of_mem_drop hr)) h₃
  push_cast at hfirst hmiddle hlast
  rintro x (hx | hx)
  · unfold I₁ at hx
    by_cases hc : x ≤ 45252/10000
    · exact hmiddle ⟨by linarith [hx.1],by linarith⟩
    · exact hfirst ⟨by linarith,by linarith [hx.2]⟩
  · unfold I₂ at hx
    exact hlast ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem intervals_below_cF : I₁ ∪ I₂ ⊆ Set.Iio freimanConstant := by
  rintro x (hx | hx)
  · unfold I₁ at hx
    exact lt_of_le_of_lt hx.2 (by linarith [cF_bounds.1])
  · unfold I₂ at hx
    exact lt_of_le_of_lt hx.2 (by linarith [cF_bounds.1])

theorem original_interval (a : Family original) (ca : Cells)
    (h : a.check ca && originalChain a.rows) :
    Set.Icc targetLower targetUpper ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  simp only [originalChain,Bool.and_eq_true] at h
  have hm := rational_chain (Family.sound h.1) h.2.2
  apply Set.Subset.trans _ hm
  apply Set.Icc_subset_Icc <;> norm_num [targetLower,targetUpper]

theorem common_interior (a : Family original) (b : Family extended) (ca cb : Cells)
    (h : belowCheck a b ca cb = true) :
    (interior ((lagrangeSpectrum ∩ markovSpectrum) ∩ Set.Iio freimanConstant)).Nonempty := by
  have hs : Set.Ioo (451104888/100000000 : ℝ) (452/100) ⊆
      interior ((lagrangeSpectrum ∩ markovSpectrum) ∩ Set.Iio freimanConstant) := by
    apply interior_maximal _ isOpen_Ioo
    intro x hx
    have hm : x ∈ I₁ ∪ I₂ := .inr ⟨hx.1.le,hx.2.le⟩
    exact ⟨below_hall_ray a b ca cb h hm,intervals_below_cF hm⟩
  exact ⟨4515/1000,hs ⟨by norm_num,by norm_num⟩⟩

end Intervals
