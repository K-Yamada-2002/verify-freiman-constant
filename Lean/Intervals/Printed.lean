import Intervals.Main

/-! Exact initial intervals printed in Appendices A and B. The order
and the one-based IDs agree with the two tables of intervals.tex. -/
namespace Intervals
open Berstein HallRay.ContinuedFraction Spectrum ClosedTable ClosedTable.Exact
open Spectrum.Language (original extended)

structure Printed (F : Language) where
  left : Word
  right : Word
  center : PartialQuotient
  p : ℚ
  q : ℚ
  lower : Number F
  upper : Number F
  deriving DecidableEq

variable {F : Language}

def Row.view (r : Row F) : Printed F :=
  ⟨r.entry.left,r.entry.right,r.core.center,r.entry.p,r.entry.q,r.lower,r.upper⟩

namespace Printed

def interval (v : Printed F) : FiniteCover.Interval (Number F) := ⟨v.lower,v.upper⟩

def Valid (v : Printed F) : Prop :=
  (∀ x ∈ J F v.left v.right v.p v.q,
    ∃ a ∈ tailSet F v.left, ∃ b ∈ tailSet F v.right, x = a+b) ∧
  (∀ x ∈ Set.Icc (eval v.lower) (eval v.upper),
    x-v.center.val ∈ J F v.left v.right v.p v.q) ∧
  eval (backgroundValue F) ≤ eval v.lower ∧
  ∀ l u, Admissible F v.left l → Admissible F v.right u →
    ∀ i : ℤ, i ≠ 0 → localValue (Freiman.glueAt v.center l u) i ≤ eval v.lower

theorem valid {rs : List (Row F)} {vs : List (Printed F)}
    (h : ∀ r ∈ rs, r.Sound) (he : rs.map Row.view = vs) : ∀ v ∈ vs, v.Valid := by
  subst vs
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact (h r hr).proposition

private def record (a b : Word) (c : PartialQuotient) (p q : ℕ) (lo hi : Number F) :
    Printed F := ⟨a,b,c,p/32,q/32,lo,hi⟩

private def dec (q : ℚ) : Number F := ofRat q

local instance numeral (n : ℕ) [NeZero n] : OfNat PartialQuotient n :=
  ⟨⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩

def ray : List (Printed original) := [
  record [3,2,1,1,3] [4,3,2,2] 4 0 4 cF (dec 4.527851451), -- ID 1
  record [4,3,2,2] [3,2,1,1,3] 4 2 31 (dec 4.527840509) (dec 4.527999176), -- ID 2
  record [4,3,2,3] [3,2,1,1,3] 4 2 31 (dec 4.527950052) (dec 4.528081536), -- ID 3
  record [4,3,2,2] [3,2,1,1,2] 4 2 31 (dec 4.528078987) (dec 4.528311563), -- ID 4
  record [3,1,3] [3,1,3] 4 3 28 (dec 4.528170398) (dec 4.530731725), -- ID 5
  record [3,2,1] [4,3,1] 4 1 31 (dec 4.528615391) (dec 4.532178825), -- ID 6
  record [3,1] [3,1] 4 4 26 (dec 4.532138616) (dec 4.555654286), -- ID 7
  record [3,1] [3,2] 4 1 31 (dec 4.555244847) (dec 4.578046049), -- ID 8
  record [3,3] [3,1,1] 4 2 31 (dec 4.577688789) (dec 4.587088669), -- ID 9
  record [3,2] [3,2] 4 4 30 (dec 4.582911318) (dec 4.594642155), -- ID 10
  record [3,2] [3,3] 4 0 31 (dec 4.592998956) (dec 4.603802731), -- ID 11
  record [2,1,2] [4,3,1] 4 18 31 (dec 4.602833679) (dec 4.605562877), -- ID 12
  record [4,3,1] [2,1,2,3,1] 4 16 31 (dec 4.605194377) (dec 4.605736663), -- ID 14
  record [3,3,2] [3,3,3] 4 1 31 (dec 4.605712723) (dec 4.606674104), -- ID 15
  record [3,3] [3,3] 4 4 30 (dec 4.605874665) (dec 4.612266290), -- ID 16
  record [3,3,1] [3,3,1] 4 2 28 (dec 4.609763593) (dec 4.612358705), -- ID 17
  record [4,3,1] [2,1,1,1] 4 1 14 (dec 4.612305571) (dec 4.614608518), -- ID 18
  record [4,3,2] [2,1,1,1] 4 19 24 (dec 4.614260675) (dec 4.615061201), -- ID 20
  record [4,3,1] [2,1,1,1,1] 4 0 31 (dec 4.615055251) (dec 4.617711528), -- ID 23
  record [4,3,1,3,1] [2,1,1,1,1,3] 4 17 29 (dec 4.617697165) (dec 4.617777204), -- ID 26
  record [2,1,1,3,2,1] [4,2,1,1,3,3] 4 27 31 (dec 4.617772054) (dec 4.617783106), -- ID 27
  record [2,1,1,3,2] [4,2,1,1,2] 4 0 31 (dec 4.617778205) (dec 4.618089603), -- ID 28
  record [2,1,1,3] [4,2,1,1,1] 4 1 13 (dec 4.617834329) (dec 4.618391098), -- ID 29
  record [4,3,3] [2,1,1,2] 4 1 4 (dec 4.618321335) (dec 4.618544816), -- ID 30
  record [2,1,1,3] [4,2,1,2] 4 1 15 (dec 4.618463657) (dec 4.619137898), -- ID 31
  record [4,2,1] [2,1,1,3] 4 0 31 (dec 4.618694727) (dec 4.620242847), -- ID 32
  record [2,1,1] [4,3,1] 4 19 24 (dec 4.620015168) (dec 4.622090626), -- ID 33
  record [4,3,3] [2,1,1,3] 4 0 13 (dec 4.621861505) (dec 4.622450753), -- ID 34
  record [4,3,2] [2,1,1,3] 4 1 30 (dec 4.622377462) (dec 4.623854339), -- ID 35
  record [2,1] [3,1] 4 1 31 (dec 4.623756324) (dec 4.670366183), -- ID 36
  record [3,2] [2,1,1] 4 2 31 (dec 4.670316085) (dec 4.688046876), -- ID 37
  record [2,2] [3,1,1] 4 0 29 (dec 4.684143987) (dec 4.703111155), -- ID 38
  record [2,3] [3,1] 4 1 31 (dec 4.698300098) (dec 4.721954809), -- ID 39
  record [3,3] [2,2,1] 4 0 31 (dec 4.720700656) (dec 4.730114747), -- ID 40
  record [2,1] [2,1] 4 4 26 (dec 4.724696004) (dec 4.769541459), -- ID 41
  record [2,1] [2,2] 4 0 31 (dec 4.767820276) (dec 4.813453432), -- ID 42
  record [2,3] [2,1,1] 4 2 31 (dec 4.813399787) (dec 4.831955636), -- ID 43
  record [1,1] [3,1] 4 0 15 (dec 4.822222046) (dec 4.869350469), -- ID 44
  record [3,2] [1,1,2] 4 3 31 (dec 4.868549083) (dec 4.887544714), -- ID 45
  record [3,1] [1,1,1] 4 2 31 (dec 4.876152824) (dec 4.921209021), -- ID 46
  record [1,1] [2,1] 4 0 31 (dec 4.916561669) (dec 5.028988214), -- ID 47
  record [2,2] [1,1,1] 4 3 31 (dec 5.023079227) (dec 5.064296271), -- ID 48
  record [1,2] [2,1] 4 4 30 (dec 5.061295151) (dec 5.122414554), -- ID 49
  record [1,2] [2,2] 4 1 31 (dec 5.104954511) (dec 5.158485124), -- ID 50
  record [1,1] [1,1] 4 4 26 (dec 5.137440636) (dec 5.252168341), -- ID 51
  record [1,1] [1,2] 4 0 31 (dec 5.251911550) (dec 5.374019906), -- ID 52
  record [1,1] [1,3] 4 1 29 (dec 5.327175990) (dec 5.422678546), -- ID 53
  record [1,2] [1,2] 4 4 30 (dec 5.397894298) (dec 5.467133929), -- ID 54
  record [1,2] [1,3] 4 0 18 (dec 5.459095681) (dec 5.497523684), -- ID 55
  record [1,3] [1,2,1] 4 1 30 (dec 5.485783685) (dec 5.524726426), -- ID 56
  record [3,2,1] [4,2,1] 5 0 31 (dec 5.522652641) (dec 5.527078281), -- ID 57
  record [3,2,2] [4,3,1] 5 2 28 (dec 5.525777279) (dec 5.527546990), -- ID 58
  record [3,2,1] [4,3,3] 5 0 6 (dec 5.527121828) (dec 5.527698648), -- ID 59
  record [3,2,1] [4,3,2] 5 0 13 (dec 5.527586859) (dec 5.528909437)] -- ID 60

def upperGroup : List (Printed original) := [
  record [3,2,3] [4,3,1] 4 2 29 (dec 4.525091633728) (dec 4.525614219680), -- ID 1
  record [3,2,3,3,3] [4,3,1,3,3,1] 4 2 31 (dec 4.525614193148) (dec 4.525622703876), -- ID 2
  record [3,2,3,2,1,3] [4,3,1,3,1,2,1] 4 1 30 (dec 4.525621402492) (dec 4.525628376637), -- ID 3
  record [3,2,3,3] [4,3,1,3] 4 3 28 (dec 4.525627944386) (dec 4.525747429258), -- ID 4
  record [3,2,2] [4,3,1,1] 4 2 31 (dec 4.525740713226) (dec 4.527184427172), -- ID 5
  record [3,2,2] [4,3,1] 4 2 28 (dec 4.525777278416) (dec 4.527546990114), -- ID 6
  record [3,2,2,3,1] [4,3,1,2,1] 4 2 29 (dec 4.527506149077) (dec 4.527604057467), -- ID 7
  record [3,2,2,3,1,2,1,3] [4,3,1,2,1,3,1] 4 27 31 (dec 4.527603974652) (dec 4.527604382331), -- ID 8
  record [3,2,2,3,1,3] [4,3,1,2,1,3] 4 3 30 (dec 4.527604334807) (dec 4.527614205048), -- ID 9
  record [3,2,2,3,3] [4,3,1,3,3] 4 2 28 (dec 4.527612718641) (dec 4.527628726865), -- ID 10
  record [3,2,2,3,3,3,1] [4,3,1,3,3,2,1] 4 2 29 (dec 4.527628450729) (dec 4.527629295157), -- ID 11
  record [3,2,2,3,3,3,1,3,3] [4,3,1,3,3,2,1,3,3] 4 2 29 (dec 4.527629289219) (dec 4.527629297174), -- ID 12
  record [3,2,2,3,3,3,1,2,1,3] [4,3,1,3,3,2,1,3,1,3] 4 4 30 (dec 4.527629296934) (dec 4.527629301379), -- ID 13
  record [3,2,2,3,3,3,1,3] [4,3,1,3,3,2,1,3] 4 3 30 (dec 4.527629298038) (dec 4.527629382710)] -- ID 14

def extendedGroup : List (Printed extended) := [
  record [1,2,1,3,2,1,3] [1,3,1,2,3,1,3] 3 2 29 (dec 4.521733145793) (dec 4.521749187292), -- ID 1
  record [1,2,1,3,2] [1,3,1,2,3] 3 1 31 (dec 4.521746986561) (dec 4.522197857403), -- ID 2
  record [1,2,1,3] [1,3,1,2,2] 3 1 14 (dec 4.521829510547) (dec 4.522676080222), -- ID 3
  record [1,2,1,3] [1,3,1,2,1,1] 3 1 14 (dec 4.522583024490) (dec 4.523414213643), -- ID 4
  record [1,2,1,3,1] [1,3,1,2,2] 3 1 29 (dec 4.522860742191) (dec 4.523752687998), -- ID 5
  record [1,2,1,3,1] [1,3,1,2,1,1] 3 3 26 (dec 4.523675600315) (dec 4.524381058392), -- ID 6
  record [3,2,3,1] [4,3,1] 4 2 31 (dec 4.524218528701) (dec 4.525320239575), -- ID 7
  record [1,2,1,2] [1,3,1,1] 3 4 30 (dec 4.511048877943) (dec 4.516468406695), -- ID 8
  record [1,2,1,3] [1,3,1,1] 3 1 27 (dec 4.515235708208) (dec 4.519857917686), -- ID 9
  record [1,2,1,3,1] [1,3,1,1,1,2] 3 3 27 (dec 4.519543072596) (dec 4.520265261347)] -- ID 10

def chain (lo hi : Number F) (vs : List (Printed F)) : Bool :=
  FiniteCover.check interval le (fun _ => true) lo hi vs

def Covers (vs : List (Printed F)) (x : ℝ) : Prop :=
  ∃ v ∈ vs, x ∈ Set.Icc (eval v.lower) (eval v.upper)

theorem covered {lo hi : Number F} {vs : List (Printed F)}
    (h : chain lo hi vs = true) {x : ℝ} (hx : x ∈ Set.Icc (eval lo) (eval hi)) :
    Covers vs x := by
  obtain ⟨v,hv,_,hx⟩ := FiniteCover.check_sound _ _ _ eval le_sound _ _ _ h x hx
  exact ⟨v,hv,hx⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ray_validated : chain cF (ofRat (5528909437/10^9)) ray = true := by decide +kernel

theorem upper_validated : chain (ofRat (4525091633728/10^12)) (ofRat (4527629382710/10^12))
    upperGroup = true := by decide +kernel

theorem middle_validated : chain (ofRat (4521733145793/10^12)) (ofRat (4525320239575/10^12))
    (extendedGroup.take 7) = true := by decide +kernel

theorem lower_validated : chain (ofRat (4511048877943/10^12)) (ofRat (4520265261347/10^12))
    (extendedGroup.drop 7) = true := by decide +kernel

theorem unit_covered {x : ℝ} (hx : x ∈ Set.Icc freimanConstant (freimanConstant+1)) :
    Covers ray x := by
  apply covered ray_validated
  rw [eval_cF,eval_ofRat]
  exact ⟨hx.1,by push_cast; linarith [hx.2,cF_bounds.2]⟩

theorem below_covered {x : ℝ} (hx : x ∈ I₁ ∪ I₂) :
    Covers upperGroup x ∨ Covers extendedGroup x := by
  rcases hx with hx | hx
  · unfold I₁ at hx
    by_cases hc : x ≤ 45252/10000
    · obtain ⟨v,hv,hm⟩ := covered middle_validated (x := x) (by
        rw [eval_ofRat,eval_ofRat]
        push_cast
        exact ⟨by linarith [hx.1],by linarith⟩)
      exact .inr ⟨v,List.mem_of_mem_take hv,hm⟩
    · left
      apply covered upper_validated
      rw [eval_ofRat,eval_ofRat]
      push_cast
      exact ⟨by linarith,by linarith [hx.2]⟩
  · unfold I₂ at hx
    obtain ⟨v,hv,hm⟩ := covered lower_validated (x := x) (by
      rw [eval_ofRat,eval_ofRat]
      push_cast
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    exact .inr ⟨v,List.mem_of_mem_drop hv,hm⟩

end Printed
end Intervals
