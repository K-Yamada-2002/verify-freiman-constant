import Intervals.Printed

/-! One acceptance predicate for the distribution. The two factors
correspond to the small checker and the streamed geometry replay. -/
namespace Intervals
open Berstein Spectrum ClosedTable
open Spectrum.Language (original extended)

structure Paper where
  originalRows : Family original
  extendedRows : Family extended
  rayRows : Family original

structure Witnesses where
  originalCells : Cells
  extendedCells : Cells
  rayCells : Cells

namespace Paper

def labels {F : Language} (f : Family F) : Bool :=
  f.table.semanticCheck && f.rowsCheck

def matchesAppendices (p : Paper) : Bool :=
  decide ((appendixA p.rayRows.rows).map Row.view = Printed.ray ∧
    p.originalRows.rows.map Row.view = Printed.upperGroup ∧
    p.extendedRows.rows.map Row.view = Printed.extendedGroup)

def small (p : Paper) : Bool :=
  p.matchesAppendices &&
  labels p.originalRows && originalChain p.originalRows.rows &&
  labels p.extendedRows && extendedChains p.extendedRows.rows &&
  labels p.rayRows && rayChain (appendixA p.rayRows.rows) && segmentChain p.rayRows.rows

def replay {F : Language} (T : Table F) (cells : Cells) : Bool :=
  T.input.sides.all GraphCertificate.checkPrepared &&
  (List.range (T.input.states*T.input.states)).all
    (fun g => GraphCertificate.checkGeometry T.input T.alive g (cells g))

def check (p : Paper) (w : Witnesses) : Bool :=
  p.small && replay p.originalRows.table w.originalCells &&
  replay p.extendedRows.table w.extendedCells && replay p.rayRows.table w.rayCells

theorem assemble {F : Language} {f : Family F} {cells : Cells}
    (hl : labels f = true) (hr : replay f.table cells = true) : f.check cells = true := by
  simp only [labels,replay,Family.check,Table.check,Bool.and_eq_true] at *
  exact ⟨⟨⟨hl.1,hr.1⟩,hr.2⟩,hl.2⟩

theorem matched_rows {p : Paper} {w : Witnesses} (h : p.check w = true) :
    (appendixA p.rayRows.rows).map Row.view = Printed.ray ∧
    p.originalRows.rows.map Row.view = Printed.upperGroup ∧
    p.extendedRows.rows.map Row.view = Printed.extendedGroup := by
  simp only [check,small,matchesAppendices,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,_⟩,_⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨he,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
  exact he

/-- One Boolean hypothesis gives the two paper inclusions and the
supplementary segment, and keeps all three row soundness results available. -/
theorem sound (p : Paper) (w : Witnesses) (h : p.check w = true) :
    (Set.Ici freimanConstant ⊆ lagrangeSpectrum ∩ markovSpectrum) ∧
    (I₁ ∪ I₂ ⊆ lagrangeSpectrum ∩ markovSpectrum) ∧
    (Set.Icc freimanConstant 6 ⊆ lagrangeSpectrum ∩ markovSpectrum) ∧
    (∀ r ∈ p.rayRows.rows, r.Sound) ∧
    (∀ r ∈ p.originalRows.rows, r.Sound) ∧ (∀ r ∈ p.extendedRows.rows, r.Sound) := by
  simp only [check,small,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,ha⟩,hb⟩,hc⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,la⟩,oa⟩,lb⟩,ob⟩,lc⟩,rc⟩,sc⟩ := hs
  have a := assemble la ha
  have b := assemble lb hb
  have c := assemble lc hc
  have below : belowCheck p.originalRows p.extendedRows w.originalCells w.extendedCells = true := by
    simp only [belowCheck,Bool.and_eq_true]
    exact ⟨⟨⟨a,oa⟩,b⟩,ob⟩
  exact ⟨hall_ray_of_full _ _ c rc,below_hall_ray _ _ _ _ below,
    ray_segment _ _ (Bool.and_eq_true_iff.mpr ⟨c,sc⟩),Family.sound c,Family.sound a,Family.sound b⟩

/-- The propositions for the specific words and exact numbers in the
printed appendices after applying the one-based row selection rule. -/
theorem appendices (p : Paper) (w : Witnesses) (h : p.check w = true) :
    (∀ v ∈ Printed.ray, v.Valid) ∧ (∀ v ∈ Printed.upperGroup, v.Valid) ∧
    (∀ v ∈ Printed.extendedGroup, v.Valid) := by
  obtain ⟨_,_,_,hr,ha,hb⟩ := sound p w h
  obtain ⟨er,ea,eb⟩ := matched_rows h
  exact ⟨Printed.valid (fun r hm => hr r (appendixA_subset _ hm)) er,
    Printed.valid ha ea,Printed.valid hb eb⟩

end Paper
end Intervals
