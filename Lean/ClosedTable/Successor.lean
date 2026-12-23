import ClosedTable.State

/-! Every covered point in an adopted row has an adopted successor.
All numerical inequalities come from executable tests on the table. -/
namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphMeaning (affine_parameter)
open Freiman (Setup)

variable {F : Language} {T : Table F} [Setup]

noncomputable def sumEndpoint
    (left : RealSide T Setup.left) (right : RealSide T Setup.right) (p : ℝ) : ℝ :=
  Setup.center+left.endpoint p+right.endpoint p

theorem sumEndpoint_affine
    (left : RealSide T Setup.left) (right : RealSide T Setup.right) (p : ℝ) :
    sumEndpoint left right p = Setup.center+left.lowerValue+right.lowerValue+
      p*((left.upperValue-left.lowerValue)+(right.upperValue-right.lowerValue)) := by
  unfold sumEndpoint RealSide.endpoint
  ring

theorem sumEndpoint_parameter
    (left : RealSide T Setup.left) (right : RealSide T Setup.right)
    {lo hi x : ℝ} (hl : left.lowerValue < left.upperValue)
    (hx : x ∈ Set.Icc (sumEndpoint left right lo) (sumEndpoint left right hi)) :
    ∃ p ∈ Set.Icc lo hi, x = sumEndpoint left right p := by
  simp only [sumEndpoint_affine] at hx ⊢
  exact affine_parameter (by linarith [right.lower_le_upper]) hx

theorem children_endpoint
    (s : RealState T) {el er : Nat}
    {jl jr : Nat}
    (fl : T.ChildFacts s.left.index el jl)
    (fr : T.ChildFacts s.right.index er jr) (p : ℚ) :
    s.normalizedEndpoint ⟨el,er,p⟩ =
      (sumEndpoint (s.left.extend fl) (s.right.extend fr) p-Setup.center)/s.left.scale := by
  dsimp only [RealState.normalizedEndpoint,GraphCertificate.endpointValue]
  rw [s.left.extend_endpoint fl p,s.right.extend_endpoint fr p]
  unfold sumEndpoint
  field_simp [ne_of_gt s.left.scale_pos,ne_of_gt s.right.scale_pos]
  ring

theorem RealState.geometry_lt
    (s : RealState T) : s.geometry < T.input.states*T.input.states := by
  change s.left.index*T.input.states+s.right.index < T.input.states*T.input.states
  calc
    _ < s.left.index*T.input.states+T.input.states := Nat.add_lt_add_left s.right.index_lt _
    _ = (s.left.index+1)*T.input.states := by ring
    _ ≤ T.input.states*T.input.states := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt s.left.index_lt)

/-- Once a checked record covers the actual point and its two actual child
prefixes have been transported, the checked image bins and merged bands supply
an adopted successor state. -/
theorem adopted_successor
    (s : RealState T) (hcheck : T.Verified)
    (v : GraphCertificate.Vertex)
    (hv : GraphCertificate.checkVertex T.input T.alive s.geometry s.bin v = true)
    (left : RealSide T Setup.left) (right : RealSide T Setup.right)
    (hlindex : left.index =
      (s.left.finite.transitions[(T.input.pairs[v.pair]?.getD default).left]?.getD default).state.toNat)
    (hrindex : right.index =
      (s.right.finite.transitions[(T.input.pairs[v.pair]?.getD default).right]?.getD default).state.toNat)
    (hl : (s.left.finite.transitions[(T.input.pairs[v.pair]?.getD default).left]?.getD default).derivative.mem
      (left.scale/s.left.scale))
    (hr : (s.right.finite.transitions[(T.input.pairs[v.pair]?.getD default).right]?.getD default).derivative.mem
      (right.scale/s.right.scale))
    (hconstant :
      (s.left.finite.transitions[(T.input.pairs[v.pair]?.getD default).left]?.getD default).constant ≠ 0 →
      (s.left.finite.transitions[(T.input.pairs[v.pair]?.getD default).left]?.getD default).constant =
        (s.right.finite.transitions[(T.input.pairs[v.pair]?.getD default).right]?.getD default).constant →
      right.scale/s.right.scale = left.scale/s.left.scale)
    (hnext : Cylinders.Extends s.pair
      {leftExtension:=left.extension,rightExtension:=right.extension,leftDigits:=left.digits,
       rightDigits:=right.digits,leftState:=left.state,rightState:=right.state,
       leftLegal:=left.legal,rightLegal:=right.legal,leftAnchor:=left.anchorValue,
       rightAnchor:=right.anchorValue,leftAnchor_mem:=left.anchorValue_mem,
       rightAnchor_mem:=right.anchorValue_mem})
    (x : ℝ) (hx : x ∈ Set.Icc (sumEndpoint left right v.band.lo)
      (sumEndpoint left right v.band.hi)) :
    ∃ t : RealState T, s.Next t ∧ x ∈ t.target := by
  have hs := GraphCertificate.checkVertex_structure T.input T.alive s.geometry s.bin v hv
  simp only [s.geometry_left,s.geometry_right] at hs
  rcases hs with ⟨hpair,hfirstBound,hlastBound,hele,here,hl0,hllt,hr0,hrlt,hspine,hmapped,hmerged⟩
  obtain ⟨p,hp,hxp⟩ := sumEndpoint_parameter left right left.lower_lt_upper hx
  obtain ⟨type,ht,hselected,hpband⟩ :=
    GraphCertificate.checkMergedBand_sound T.input v hmerged p hp
  have hcuts : ∀ k ≤ T.input.bins, (T.input.grid[k]?.getD default).mem (T.exactCut k) :=
    fun k hk => (hcheck.grid k hk).1
  obtain ⟨k,hfirst,hlast,hklo,hkhi⟩ := GraphCertificate.mappedBinsCheck_cover T.input s.bin
    (s.left.finite.transitions[(T.input.pairs[v.pair]?.getD default).left]?.getD default)
    (s.right.finite.transitions[(T.input.pairs[v.pair]?.getD default).right]?.getD default)
    v hmapped hfirstBound hlastBound (T.exactCut) hcuts
    (s.right.scale/s.left.scale) (left.scale/s.left.scale) (right.scale/s.right.scale)
    s.ratio s.bin_lt hl hr (div_pos left.scale_pos s.left.scale_pos) hconstant
  have hratio : (s.right.scale/s.left.scale)*(right.scale/s.right.scale)/(left.scale/s.left.scale) =
      right.scale/left.scale := by
    field_simp [ne_of_gt s.left.scale_pos,ne_of_gt s.right.scale_pos,ne_of_gt left.scale_pos]
  rw [hratio] at hklo hkhi
  have hk : k < T.input.bins := by omega
  have hbalance := hcheck.balance hk (x := right.scale/left.scale) ⟨hklo,hkhi⟩
  have hband := hcheck.bands type ht
  have ha := GraphCertificate.checkVertex_destinations T.input T.alive s.geometry s.bin v hv
    type ht hselected k hfirst hlast
  simp only [s.geometry_left,s.geometry_right,← hlindex,← hrindex] at ha
  let t : RealState T :=
    ⟨left,right,k,hk,type,ht,ha,⟨hklo,hkhi⟩,hbalance,hband⟩
  refine ⟨t,hnext,?_⟩
  change sumEndpoint left right (T.input.bands[type]?.getD default).lo ≤ x ∧
    x ≤ sumEndpoint left right (T.input.bands[type]?.getD default).hi
  rw [hxp]
  simp only [sumEndpoint_affine]
  constructor <;> nlinarith [left.lower_le_upper,right.lower_le_upper,hpband.1,hpband.2]

/-- The actual successor property of the fully checked finite table. All
numerical assumptions are outputs of executable checks with proved semantics. -/
theorem verified_successor
    (hcheck : T.Verified)
    (s : RealState T) (x : ℝ) (hx : x ∈ s.target) :
    ∃ t : RealState T, s.Next t ∧ x ∈ t.target := by
  obtain ⟨cells,hg⟩ := hcheck.geometry s.geometry s.geometry_lt
  obtain ⟨cell,_,hbin,haccepted⟩ := GraphCertificate.checkGeometry_cell T.input T.alive s.geometry
    cells hg s.bin s.type s.bin_lt s.type_lt s.adopted
  have hS : (QBounds.mk (T.input.grid[cell.bin]?.getD default).lo
      (T.input.grid[cell.bin+1]?.getD default).hi).mem (s.right.scale/s.left.scale) := by
    rw [hbin]
    exact ⟨(hcheck.grid s.bin s.bin_lt.le).1.1.trans s.ratio.1,
      s.ratio.2.trans (hcheck.grid (s.bin+1) s.bin_lt).1.2⟩
  have hl := s.left.numeric_differences hcheck
  have hr := s.right.numeric_differences hcheck
  obtain ⟨j,hj,hv,hcovered⟩ := GraphCertificate.checkCell_coverage T.input T.alive s.geometry cell
    s.left.normalizedValue s.right.normalizedValue (s.right.scale/s.left.scale)
    (by simpa only [s.geometry_left] using hl)
    (by simpa only [s.geometry_right] using hr) hS haccepted s.type s.type_lt
    (by simpa only [hbin] using s.adopted) ((x-Setup.center)/s.left.scale)
    (by simpa only [s.geometry_left,s.geometry_right,RealState.normalizedEndpoint]
      using s.normalized_target_mem hcheck hx)
  let v := cell.vertices[j]?.getD default
  change GraphCertificate.checkVertex T.input T.alive s.geometry cell.bin v = true at hv
  rw [hbin] at hv
  have hs := GraphCertificate.checkVertex_structure T.input T.alive s.geometry s.bin v hv
  simp only [s.geometry_left,s.geometry_right] at hs
  rcases hs with ⟨hpair,hfirst,hlast,hele,here,hl0,hllt,hr0,hrlt,hspine,hmapped,hmerged⟩
  let pair := T.input.pairs[v.pair]?.getD default
  let tl := s.left.finite.transitions[pair.left]?.getD default
  let tr := s.right.finite.transitions[pair.right]?.getD default
  have lf := hcheck.sides s.left.index s.left.index_lt
  have rf := hcheck.sides s.right.index s.right.index_lt
  have hel : pair.left < T.input.extensions := by rw [← lf.transitionSize]; exact hele
  have her : pair.right < T.input.extensions := by rw [← rf.transitionSize]; exact here
  have fl := hcheck.child s.left.index_lt hel hl0
  have fr := hcheck.child s.right.index_lt her hr0
  let left := s.left.extend fl
  let right := s.right.extend fr
  have hc : tl.constant ≠ 0 → tl.constant = tr.constant →
      right.scale/s.right.scale = left.scale/s.left.scale := by
    intro hn heq
    have hnr : tr.constant ≠ 0 := by rw [← heq]; exact hn
    have hlc : left.scale/s.left.scale = eval (T.constValue tl.constant) :=
      (s.left.extend_scale fl).2 hn
    have hrc : right.scale/s.right.scale = eval (T.constValue tr.constant) :=
      (s.right.extend_scale fr).2 hnr
    rw [hlc,hrc,heq]
  have hprogress := hcheck.progress v.pair hpair
  have hnext : Cylinders.Extends s.pair
      {leftExtension:=left.extension,rightExtension:=right.extension,leftDigits:=left.digits,
       rightDigits:=right.digits,leftState:=left.state,rightState:=right.state,
       leftLegal:=left.legal,rightLegal:=right.legal,leftAnchor:=left.anchorValue,
       rightAnchor:=right.anchorValue,leftAnchor_mem:=left.anchorValue_mem,
       rightAnchor_mem:=right.anchorValue_mem} := ⟨T.word pair.left,T.word pair.right,rfl,rfl,hprogress⟩
  have hcovered' : (x-Setup.center)/s.left.scale ∈ Set.Icc
      (s.normalizedEndpoint ⟨pair.left,pair.right,v.band.lo⟩)
      (s.normalizedEndpoint ⟨pair.left,pair.right,v.band.hi⟩) := by
    simpa only [s.geometry_left,s.geometry_right,GraphCertificate.vertexLower,
      GraphCertificate.vertexUpper,RealState.normalizedEndpoint] using hcovered
  rw [children_endpoint s fl fr v.band.lo,
      children_endpoint s fl fr v.band.hi] at hcovered'
  have hxchild : x ∈ Set.Icc (sumEndpoint left right v.band.lo)
      (sumEndpoint left right v.band.hi) := by
    constructor
    · have h := (div_le_div_iff_of_pos_right s.left.scale_pos).mp hcovered'.1
      linarith
    · have h := (div_le_div_iff_of_pos_right s.left.scale_pos).mp hcovered'.2
      linarith
  exact adopted_successor s hcheck v hv left right rfl rfl
    (s.left.extend_scale fl).1 (s.right.extend_scale fr).1 hc hnext x hxchild

end ClosedTable
