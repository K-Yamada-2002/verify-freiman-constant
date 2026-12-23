import Spectrum.Blocks
import Spectrum.Center

/-! Realization in both spectra and reduction to a closed interval of length one. -/
namespace Spectrum
open Berstein HallRay.ContinuedFraction Filter
open scoped Topology

namespace Blocks

theorem radius {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 2 * (1/4 : ℝ) ^ (r/2) < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1/4 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (h.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/2))).exists
  refine ⟨2*n,?_⟩
  change (1/4 : ℝ)^n < ε/2 at hn
  rw [show 2*n/2 = n by omega]
  linarith

theorem late_upper {F : Language} {z : BiSequence} {x B : ℝ}
    (hz : Centered F z x) (hb : BackgroundBound F B) (hbx : B ≤ x)
    (y : ℝ) (hy : x < y) :
    ∀ᶠ p : ℕ in atTop, localValue (copies z) p < y := by
  obtain ⟨N,hN⟩ := hz.tails
  obtain ⟨r,hr⟩ := radius (sub_pos.mpr hy)
  filter_upwards [eventually_ge_atTop ((anchor (N+2*r) + N + r).toNat)] with p hp
  by_cases h : ∃ n, anchor n - N - r ≤ p ∧ (p : ℤ) ≤ anchor n + N + r
  · obtain ⟨n,hn⟩ := h
    have hn' : N+2*r ≤ n := by
      by_contra! hlt
      have hh := separated hlt
      omega
    have hc := close (copies z) z p (p-anchor n) r (by
      intro d hd hd'
      rw [inside_eq z (n := n) (by unfold Inside; omega)]
      congr 1
      omega)
    linarith [(abs_le.mp hc).2,hz.dominant (p-anchor n)]
  · have hw := far_background hz hN h
    have hc := close (copies z) (window (copies z) p r) p 0 r (by
      intro d hd hd'
      rw [zero_add,window,if_pos ⟨hd,hd'⟩])
    linarith [(abs_le.mp hc).2,hb _ hw]

theorem often_lower {F : Language} {z : BiSequence} {x : ℝ}
    (hz : Centered F z x) (y : ℝ) (hy : y < x) :
    ∃ᶠ p : ℕ in atTop, y < localValue (copies z) p := by
  obtain ⟨r,hr⟩ := radius (sub_pos.mpr hy)
  rw [frequently_atTop]
  intro m
  let n := m+r
  have ha : (m : ℤ) ≤ anchor n := by
    unfold anchor n
    push_cast
    nlinarith [sq_nonneg ((m : ℤ)+r)]
  refine ⟨(anchor n).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ anchor n)]
  have hc := close (copies z) z (anchor n) 0 r (by
    intro d hd hd'
    rw [inside_eq z (n := n) (by unfold Inside n; omega)]
    congr 1
    omega)
  linarith [(abs_le.mp hc).1,hz.center]

end Blocks

/-- The direct argument in §4.2, including equality at the background threshold. -/
theorem Centered.lagrange {F : Language} {z : BiSequence} {x B : ℝ}
    (hz : Centered F z x) (hb : BackgroundBound F B) (hbx : B ≤ x) :
    x ∈ lagrangeSpectrum := by
  have hu := Blocks.late_upper hz hb hbx
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => localValue (Blocks.copies z) n) :=
    isBoundedUnder_of_eventually_le ((hu (x+1) (by linarith)).mono (fun _ h => h.le))
  have hlo : BddBelow (Set.range fun n : ℕ => localValue (Blocks.copies z) n) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (one_le_partialQuotient _).trans (digit_le_localValue _ _)
  have hcob := (hlo.isBoundedUnder_of_range (f := atTop)).isCoboundedUnder_flip
  exact ⟨Blocks.copies z,hbdd,le_antisymm ((le_limsup_iff hcob hbdd).mpr
    (Blocks.often_lower hz)) ((limsup_le_iff hcob hbdd).mpr hu)⟩

theorem Centered.both {F : Language} {z : BiSequence} {x B : ℝ}
    (hz : Centered F z x) (hb : BackgroundBound F B) (hbx : B ≤ x) :
    x ∈ lagrangeSpectrum ∩ markovSpectrum :=
  ⟨hz.lagrange hb hbx,hz.markov⟩

/-- A single unit of centered realizations suffices for the full ray. -/
theorem ray_of_unit {F : Language} {B c : ℝ}
    (hb : BackgroundBound F B) (hbc : B ≤ c)
    (fill : ∀ x ∈ Set.Icc c (c+1), ∃ z, Centered F z x) :
    Set.Ici c ⊆ lagrangeSpectrum ∩ markovSpectrum := by
  intro t ht
  change c ≤ t at ht
  let k := ⌊t-c⌋₊
  have hl : (k : ℝ) ≤ t-c := Nat.floor_le (by linarith)
  have hu : t-c < (k : ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨z,hz⟩ := fill (t-k) ⟨by linarith,by linarith⟩
  have h := hz.raise k
  rw [sub_add_cancel] at h
  exact h.both hb (hbc.trans ht)

end Spectrum
