import Intervals.Main

/-! The first appendix row gives a closed kernel theorem at the exact
left endpoint. Only the two extrema and the noncentral estimate are
needed to realize this point, so no graph replay occurs here. -/
namespace Intervals
open Berstein HallRay.ContinuedFraction Spectrum ClosedTable ClosedTable.Exact
open Spectrum.Language (original)

namespace Endpoint

def a : Word := [⟨3,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨3,by decide⟩]
def b : Word := [⟨4,by decide⟩,⟨3,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩]
def core : Spectrum.Certificate original := ⟨a,b,⟨4,by decide⟩,1,0,cF⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem exact_lower :
    4 + sInf (tailSet original a) + sInf (tailSet original b) = freimanConstant := by
  have he : shifted original 4 a b 0 = some cF := by decide +kernel
  have h := shifted_eval he
  rw [eval_cF] at h
  norm_num [point] at h
  linarith

theorem checked : core.check = true := by decide +kernel

theorem centered : ∃ z, Centered original z freimanConstant := by
  have ha : sInf (tailSet original a) ∈ tailSet original a := by
    have h := (tail_endpoints (show afterWord original 0 a = some 1 by decide)).1
    rw [h.csInf_eq]
    exact h.1
  have hb : sInf (tailSet original b) ∈ tailSet original b := by
    have h := (tail_endpoints (show afterWord original 0 b = some 0 by decide)).1
    rw [h.csInf_eq]
    exact h.1
  obtain ⟨l,hl,hel⟩ := ha
  obtain ⟨r,hr,her⟩ := hb
  refine ⟨_,Certificate.centered checked l r hl hr eval_cF.le ?_⟩
  rw [← hel,← her]
  norm_num [core]
  exact exact_lower

end Endpoint

theorem freiman_mem : freimanConstant ∈ lagrangeSpectrum ∩ markovSpectrum := by
  obtain ⟨_,hz⟩ := Endpoint.centered
  exact hz.both (background_bound original) background_lt_cF.le

theorem freiman_add_nat_mem (k : ℕ) :
    freimanConstant + k ∈ lagrangeSpectrum ∩ markovSpectrum := by
  obtain ⟨_,hz⟩ := Endpoint.centered
  exact (hz.raise k).both (background_bound original)
    (background_lt_cF.le.trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))

end Intervals
