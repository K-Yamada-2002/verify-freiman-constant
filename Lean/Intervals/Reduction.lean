import Intervals.Local
import Intervals.Paper

/-!
# Reduction to the sumset assertions of the two appendices

The only hypotheses in the two inclusions below concern the filling of
the 78 specific T-intervals. All comparisons and noncentral estimates
are proved for those words in Lean, independently of the large tables.
-/
namespace Intervals
open Berstein Spectrum ClosedTable ClosedTable.Exact
open Spectrum.Language (original extended)

namespace Printed
variable {F : Language} {v : Printed F}

def Filled (v : Printed F) : Prop :=
  ∀ y ∈ J F v.left v.right v.p v.q,
    ∃ a ∈ tailSet F v.left, ∃ b ∈ tailSet F v.right, y = a+b

/-- Only the words, closed table and root covers enter the sumset proof.
No numerical noncentral bound or chain check is required. -/
def checkSums (vs : List (Printed F)) (f : Family F) (cells : Cells) : Bool :=
  decide (f.rows.map Row.view = vs) && f.table.check cells && f.rows.all (Row.sumCheck f.table)

theorem sumsets {vs : List (Printed F)} {f : Family F} {cells : Cells}
    (h : checkSums vs f cells = true) : ∀ v ∈ vs, v.Filled := by
  simp only [checkSums,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,ht⟩,hs⟩ := h
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact (Row.covered (Table.verified ht) (List.all_eq_true.mp hs r hr)).sumset

theorem checkSums_of_subset {vs : List (Printed F)} {f : Family F} {cells : Cells}
    (hf : f.check cells = true) {rs : List (Row F)} (hs : rs ⊆ f.rows) (he : rs.map Row.view = vs) :
    checkSums vs {f with rows := rs} cells = true := by
  obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp hf
  simp only [checkSums,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨he,ht⟩,List.all_eq_true.mpr ?_⟩
  intro r hm
  have hc : r.check f.table = true := List.all_eq_true.mp hr r (hs hm)
  simp only [Row.check,Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1

theorem LocalFacts.centered (h : v.LocalFacts) (hf : v.Filled)
    {x : ℝ} (hx : x ∈ Set.Icc (eval v.lower) (eval v.upper)) : ∃ z, Centered F z x := by
  obtain ⟨_,⟨l,hl,rfl⟩,_,⟨u,hu,rfl⟩,he⟩ := hf _ (h.inside x hx)
  refine ⟨Freiman.glueAt v.center l u,centered_of_sides (a := v.left) (b := v.right) ?_ ?_ ?_ ?_⟩
  · rwa [Freiman.leftDigits_glueAt]
  · rwa [Freiman.rightDigits_glueAt]
  · rw [Freiman.localValue_glueAt_zero]
    linarith
  · exact fun i hi => (h.noncentral l u hl hu i hi).trans hx.1

theorem LocalFacts.both (h : v.LocalFacts) (hf : v.Filled)
    {x : ℝ} (hx : x ∈ Set.Icc (eval v.lower) (eval v.upper)) :
    x ∈ lagrangeSpectrum ∩ markovSpectrum := by
  obtain ⟨_,hz⟩ := h.centered hf hx
  exact hz.both (background_bound F) (h.background.trans hx.1)

/-- Theorem 1.1(i) from precisely the sumsets in Appendix A. -/
theorem ray_of_filling (fill : ∀ v ∈ ray, v.Filled) :
    Set.Ici freimanConstant ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  apply ray_of_unit (background_bound original) background_lt_cF.le
  intro x hx
  obtain ⟨v,hv,hm⟩ := unit_covered hx
  exact (ray_local v hv).centered (fill v hv) hm

/-- Theorem 1.2 from precisely the sumsets in Appendix B. -/
theorem below_of_filling (upper : ∀ v ∈ upperGroup, v.Filled)
    (lower : ∀ v ∈ extendedGroup, v.Filled) :
    I₁ ∪ I₂ ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  intro x hx
  rcases below_covered hx with ⟨v,hv,hm⟩ | ⟨v,hv,hm⟩
  · exact (upper_local v hv).both (upper v hv) hm
  · exact (extended_local v hv).both (lower v hv) hm

/-- One closed table and the 54 root covers in Appendix A suffice. -/
theorem ray_of_table (f : Family original) (cells : Cells) (h : checkSums ray f cells = true) :
    Set.Ici freimanConstant ⊆ lagrangeSpectrum ∩ markovSpectrum :=
  ray_of_filling (sumsets h)

/-- The other two tables and the 14 + 10 root covers in Appendix B suffice. -/
theorem below_of_tables (a : Family original) (b : Family extended) (ca cb : Cells)
    (ha : checkSums upperGroup a ca = true) (hb : checkSums extendedGroup b cb = true) :
    I₁ ∪ I₂ ⊆ lagrangeSpectrum ∩ markovSpectrum :=
  below_of_filling (sumsets ha) (sumsets hb)

end Printed

/-- Restrict the larger distribution check to the two printed appendices. -/
theorem Paper.appendix_checks (p : Paper) (w : Witnesses) (h : p.check w = true) :
    Printed.checkSums Printed.ray {p.rayRows with rows := appendixA p.rayRows.rows} w.rayCells = true ∧
    Printed.checkSums Printed.upperGroup p.originalRows w.originalCells = true ∧
    Printed.checkSums Printed.extendedGroup p.extendedRows w.extendedCells = true := by
  obtain ⟨er,ea,eb⟩ := Paper.matched_rows h
  simp only [Paper.check,Paper.small,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,ha⟩,hb⟩,hc⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,la⟩,_⟩,lb⟩,_⟩,lc⟩,_⟩,_⟩ := hs
  exact ⟨Printed.checkSums_of_subset (Paper.assemble lc hc) (appendixA_subset _) er,
    Printed.checkSums_of_subset (Paper.assemble la ha) (fun _ hm => hm) ea,
    Printed.checkSums_of_subset (Paper.assemble lb hb) (fun _ hm => hm) eb⟩

/-- The checked V2 distribution supplies all sumset hypotheses. -/
theorem Paper.filled (p : Paper) (w : Witnesses) (h : p.check w = true) :
    (∀ v ∈ Printed.ray, v.Filled) ∧ (∀ v ∈ Printed.upperGroup, v.Filled) ∧
    (∀ v ∈ Printed.extendedGroup, v.Filled) := by
  obtain ⟨a,b,c⟩ := p.appendix_checks w h
  exact ⟨Printed.sumsets a,Printed.sumsets b,Printed.sumsets c⟩

end Intervals
