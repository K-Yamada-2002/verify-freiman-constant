import ClosedTable.Check

namespace ClosedTable
open Berstein HallRay.ContinuedFraction Spectrum Exact
open Berstein.GraphCertificate (checkGeometry checkPrepared)
open Berstein.GraphMeaning (shapeImage)
variable {F : Language} {T : Table F}

namespace Table

theorem ref_mem (T : Table F) (i : Nat) : eval (T.ref i) ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ref
  split
  · have hz : contains ⟨0,1⟩ (zeta F) = true := by cases F <;> decide +kernel
    simpa only [QBounds.mem, Rat.cast_zero, Rat.cast_one, Set.mem_Icc] using contains_sound _ _ hz
  · have h := unit F (T.meaning i).state
    unfold start first
    split
    · exact ⟨h.1.trans h.2.1.le,h.2.2⟩
    · exact ⟨h.1,h.2.1.le.trans h.2.2⟩

structure SideFacts (T : Table F) (i : Nat) : Prop where
  shape : 0 ≤ (T.meaning i).shape.lo ∧ (T.meaning i).shape.lo ≤ (T.meaning i).shape.hi ∧
    (T.meaning i).shape.hi ≤ 1
  outer : (T.side i).shape.lo ≤ (T.meaning i).shape.lo ∧
    (T.meaning i).shape.hi ≤ (T.side i).shape.hi ∧ 0 ≤ (T.side i).shape.lo
  size : (T.meaning i).raw.size = (T.side i).tails.size
  transitionSize : (T.side i).transitions.size = T.input.extensions
  anchor : (T.side i).anchor < (T.side i).tails.size
  refEq : T.raw i (T.side i).anchor = T.ref i
  emptyEq : (T.tr i 0).state = (i : Int)
  rawBounds : ∀ j < (T.side i).tails.size,
    ((T.side i).tails[j]?.getD default).mem (eval (T.raw i j)) ∧ 0 ≤ eval (T.raw i j)
  transitions : ∀ e < T.input.extensions, T.checkTransition i e = true

theorem sideFacts (i : Nat) (h : T.checkSide i = true) : SideFacts T i := by
  simp only [checkSide,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  rcases h with ⟨⟨⟨a,b,c,d,f,g,k⟩,hr⟩,ht⟩
  refine ⟨a,b,c,d,f,g,k,?_,ht⟩
  intro j hj
  refine ⟨contains_sound _ _ (hr j hj).1,?_⟩
  simpa only [Rat.cast_zero] using (contains_sound _ _ (hr j hj).2).1

structure Verified (T : Table F) : Prop where
  extensionPos : 0 < T.input.extensions
  emptyWord : T.word 0 = []
  digits : ∀ e < T.input.extensions, ∀ a ∈ T.word e, a.val ≤ 3
  progress : ∀ k < T.input.pairs.size,
    0 < (T.word (T.input.pairs[k]?.getD default).left).length +
      (T.word (T.input.pairs[k]?.getD default).right).length
  bands : ∀ k < T.input.types, 0 ≤ (T.band k).lo ∧ (T.band k).lo ≤ (T.band k).hi ∧ (T.band k).hi ≤ 1
  grid : ∀ k ≤ T.input.bins,
    (T.input.grid[k]?.getD default).mem (T.cut k) ∧ (T.cut k : ℝ) ∈ Set.Icc (1/10000 : ℝ) 10000
  sides : ∀ i < T.input.states, SideFacts T i
  prepared : ∀ i < T.input.states, checkPrepared (T.side i) = true
  geometry : ∀ g < T.input.states*T.input.states,
    ∃ cells, checkGeometry T.input T.alive g cells = true

theorem verified {cells : Cells} (h : T.check cells = true) : Verified T := by
  simp only [check,semanticCheck,dimensions,checkCuts,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hs,_,_,_,_,_,he,hw⟩,hd⟩,hp⟩,hb⟩,hc⟩,ha⟩,hr⟩,hg⟩
  refine ⟨he,hw,hd,fun k hk => (hp k hk).2.2,hb,?_,fun i hi => sideFacts i (ha i hi),?_,
    fun g hg' => ⟨cells g,hg g hg'⟩⟩
  · intro k hk
    have hcut := hc k (Nat.lt_succ_of_le hk)
    refine ⟨⟨Rat.cast_mono hcut.1,Rat.cast_mono hcut.2.1⟩,?_⟩
    simpa only [Set.mem_Icc,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      And.intro (Rat.cast_mono (K := ℝ) hcut.2.2.1) (Rat.cast_mono (K := ℝ) hcut.2.2.2)
  · intro i hi
    have hh : i < T.input.sides.size := hs ▸ hi
    simpa only [side,Array.getElem?_eq_getElem hh,Option.getD_some] using Array.all_eq_true.mp hr i hh

theorem Verified.balance (h : T.Verified) {k : Nat} (hk : k < T.input.bins) {x : ℝ}
    (hx : x ∈ Set.Icc (T.cut k : ℝ) (T.cut (k+1))) : x ∈ Set.Icc (1/10000 : ℝ) 10000 :=
  ⟨(h.grid k hk.le).2.1.trans hx.1,hx.2.trans (h.grid (k+1) hk).2.2⟩

structure ChildFacts (T : Table F) (i e j : Nat) : Prop where
  index : j < T.input.states
  digits : ∀ a ∈ T.word e, a.val ≤ 3
  state : afterWord F (T.meaning i).state (T.word e) = some (T.meaning j).state
  parity : (T.side j).parity = ((T.side i).parity != decide ((T.word e).length % 2 = 1))
  lo : cf ((T.word e).map Subtype.val) (T.start j) = some (T.raw i (T.tr i e).lowerId)
  hi : cf ((T.word e).map Subtype.val) (T.finish j) = some (T.raw i (T.tr i e).upperId)
  shapeLo : (T.meaning j).shape.lo ≤ shapeImage ((T.word e).map Subtype.val) (T.meaning i).shape.lo ∧
    shapeImage ((T.word e).map Subtype.val) (T.meaning i).shape.lo ≤ (T.meaning j).shape.hi
  shapeHi : (T.meaning j).shape.lo ≤ shapeImage ((T.word e).map Subtype.val) (T.meaning i).shape.hi ∧
    shapeImage ((T.word e).map Subtype.val) (T.meaning i).shape.hi ≤ (T.meaning j).shape.hi
  derivative : T.derivativeCheck i e j = true
  nonneg : 0 ≤ (T.meaning i).shape.lo

theorem Verified.child (h : T.Verified) {i e : Nat} (hi : i < T.input.states)
    (he : e < T.input.extensions) (ht : 0 ≤ (T.tr i e).state) :
    ChildFacts T i e (T.tr i e).state.toNat := by
  have hh := (h.sides i hi).transitions e he
  rw [checkTransition,if_neg (not_lt.mpr ht)] at hh
  simp only [activeCheck, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨a,b,c,_,_,d,f,g,k⟩,l⟩ := hh
  exact ⟨a,h.digits e he,b,c,d,f,g,k,l,(h.sides i hi).shape.1⟩

theorem Verified.empty (h : T.Verified) {i : Nat} (hi : i < T.input.states) :
    ChildFacts T i 0 i := by
  have he := (h.sides i hi).emptyEq
  have hh := h.child hi h.extensionPos (by rw [he]; exact Int.natCast_nonneg _)
  rwa [he,Int.toNat_natCast] at hh

variable {i e j : Nat}

theorem ChildFacts.transport (h : ChildFacts T i e j) (w : Word)
    (hshape : (T.meaning i).shape.mem (denominatorRatio w)) :
    let q := Normalization.scale (w ++ T.word e) (eval (T.ref j)) /
      Normalization.scale w (eval (T.ref i))
    (T.tr i e).derivative.mem q ∧
    ((T.tr i e).constant ≠ 0 → q = eval (T.constValue (T.tr i e).constant)) := by
  have hd := h.derivative
  simp only [derivativeCheck] at hd
  split at hd
  · rename_i dl dh hl hh
    simp only [Bool.and_eq_true] at hd
    refine ⟨derivative_transport w (T.word e) _ _ _ _ _ _ (T.ref_mem i).1 (T.ref_mem j).1
      hshape h.nonneg hl hh (contains_sound _ _ hd.1.1) (contains_sound _ _ hd.1.2),?_⟩
    intro hn
    have hc := hd.2
    rw [if_neg hn] at hc
    obtain ⟨_,hcross,hk⟩ := of_decide_eq_true hc
    rw [hk] at hl
    rcases hcross with hs | hc
    · exact derivative_singleton w (T.word e) _ _ _ _ (T.ref_mem i).1 (T.ref_mem j).1 hshape hs hl
    · exact derivative_constant w (T.word e) _ _ _ _ (T.ref_mem i).1 (T.ref_mem j).1 h.nonneg hc hl
  · contradiction

end Table
end ClosedTable
