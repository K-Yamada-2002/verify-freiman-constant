import ClosedTable.Extrema
import ClosedTable.Root
import Spectrum.Noncentral
import Spectrum.Lagrange

/-!
# From adopted types to an initial interval (§6)

A direct row joins adopted relative bands of a single word pair. An
entrance row joins direct rows on extended word pairs. We first check
the **entire** T-interval J and only then restrict to [L,U] as in the
appendices. The noncentral estimate may use shorter ancestor words.
-/
namespace Intervals
open Berstein HallRay.ContinuedFraction Spectrum ClosedTable ClosedTable.Exact
open Freiman (glueAt)
variable {F : Language} {T : Table F}

def extendsWord (parent child : Word) : Bool :=
  decide (parent ++ child.drop parent.length = child) &&
  (child.drop parent.length).all (fun a => decide (a.val ≤ 3))

theorem admissible_parent {a b : Word} {u : Stream}
    (h : extendsWord a b = true) (hu : Admissible F b u) : Admissible F a u := by
  simp only [extendsWord,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact admissibleTail_append_subset F a _ h.2 (by rw [h.1]; exact hu)

theorem tail_parent {a b : Word} (h : extendsWord a b = true) :
    tailSet F b ⊆ tailSet F a := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,admissible_parent h hu,rfl⟩

structure Entry (F : Language) where
  left : Word
  right : Word
  p : ℚ
  q : ℚ
  lo : Number F
  hi : Number F

def Entry.check (n : Nat) (e : Entry F) : Bool :=
  decide (0 ≤ e.p ∧ e.p < e.q ∧ e.q ≤ 1 ∧
    shifted F n e.left e.right e.p = some e.lo ∧ shifted F n e.left e.right e.q = some e.hi)

theorem Entry.ends {n : Nat} {e : Entry F} (h : e.check n = true) :
    eval e.lo = (n : ℝ)+point F e.left e.right e.p ∧
    eval e.hi = (n : ℝ)+point F e.left e.right e.q := by
  simp only [check,decide_eq_true_eq] at h
  exact ⟨shifted_eval h.2.2.2.1,shifted_eval h.2.2.2.2⟩

structure Direct (F : Language) where
  entry : Entry F
  roots : List (Root F)

def Direct.check (T : Table F) (n : Nat) (parent : Entry F) (d : Direct F) : Bool :=
  d.entry.check n &&
  extendsWord parent.left d.entry.left && extendsWord parent.right d.entry.right &&
  FiniteCover.check (fun r : Root F => ⟨r.lo,r.hi⟩) le
    (fun r => decide (r.left = d.entry.left ∧ r.right = d.entry.right) && r.check T n)
    d.entry.lo d.entry.hi d.roots

theorem Direct.fill (ht : T.Verified) {n : Nat} {parent : Entry F} {d : Direct F}
    (h : d.check T n parent = true) {x : ℝ} (hx : x ∈ Set.Icc (eval d.entry.lo) (eval d.entry.hi)) :
    ∃ a ∈ tailSet F parent.left, ∃ b ∈ tailSet F parent.right, x = n+a+b := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨r,_,hr,hm⟩ := FiniteCover.check_sound _ _ _ eval le_sound _ _ _ h.2 _ hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨a,ha,b,hb,he⟩ := Root.realizes ht hr.2 hm
  rw [hr.1.1] at ha
  rw [hr.1.2] at hb
  exact ⟨a,tail_parent h.1.1.2 ha,b,tail_parent h.1.2 hb,he⟩

structure Row (F : Language) where
  entry : Entry F
  children : List (Direct F)
  core : Spectrum.Certificate F
  upper : Number F

namespace Row

abbrev center (r : Row F) := r.core.center.val
abbrev lower (r : Row F) := r.core.bound
abbrev interval (r : Row F) : FiniteCover.Interval (Number F) := ⟨r.lower,r.upper⟩

def cover (T : Table F) (r : Row F) : Bool :=
  FiniteCover.check (fun d : Direct F => ⟨d.entry.lo,d.entry.hi⟩) le
    (Direct.check T r.center r.entry) r.entry.lo r.entry.hi r.children

def sumCheck (T : Table F) (r : Row F) : Bool :=
  r.entry.check r.center && r.cover T

def check (T : Table F) (r : Row F) : Bool :=
  r.sumCheck T &&
  extendsWord r.core.left r.entry.left && extendsWord r.core.right r.entry.right &&
  r.core.check && le r.entry.lo r.lower && le r.lower r.upper && le r.upper r.entry.hi

structure Covered (r : Row F) : Prop where
  ends : eval r.entry.lo = (r.center : ℝ)+point F r.entry.left r.entry.right r.entry.p ∧
    eval r.entry.hi = (r.center : ℝ)+point F r.entry.left r.entry.right r.entry.q
  fill : ∀ x ∈ Set.Icc (eval r.entry.lo) (eval r.entry.hi),
    ∃ a ∈ tailSet F r.entry.left, ∃ b ∈ tailSet F r.entry.right, x = r.center+a+b

structure Sound (r : Row F) : Prop extends r.Covered where
  left : extendsWord r.core.left r.entry.left = true
  right : extendsWord r.core.right r.entry.right = true
  core : r.core.check = true
  inside : Set.Icc (eval r.lower) (eval r.upper) ⊆ Set.Icc (eval r.entry.lo) (eval r.entry.hi)
  ordered : eval r.lower ≤ eval r.upper

variable {r : Row F}

theorem covered (ht : T.Verified) (h : r.sumCheck T = true) : r.Covered := by
  obtain ⟨he,hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Entry.ends he,?_⟩
  intro x hx
  unfold cover at hc
  obtain ⟨_,_,hd,hm⟩ := FiniteCover.check_sound _ _ _ eval le_sound _ _ _ hc x hx
  exact Direct.fill ht hd hm

theorem Covered.sumset (h : r.Covered) :
    ∀ x ∈ J F r.entry.left r.entry.right r.entry.p r.entry.q,
      ∃ a ∈ tailSet F r.entry.left, ∃ b ∈ tailSet F r.entry.right, x = a+b := by
  intro x hx
  obtain ⟨a,ha,b,hb,he⟩ := h.fill (r.center+x) (by
    rw [h.ends.1,h.ends.2]
    exact ⟨add_le_add_right hx.1 _,add_le_add_right hx.2 _⟩)
  exact ⟨a,ha,b,hb,by linarith⟩

theorem sound (ht : T.Verified) (h : r.check T = true) : r.Sound := by
  simp only [check,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hc,hl⟩,hr⟩,hb⟩,hlo⟩,ho⟩,hhi⟩
  exact ⟨covered ht hc,hl,hr,hb,Set.Icc_subset_Icc (le_sound _ _ hlo) (le_sound _ _ hhi),
    le_sound _ _ ho⟩

/-- The four row assertions of the propositions in §4, including
the universal quantifier over completions. -/
theorem Sound.proposition (h : r.Sound) :
    (∀ x ∈ J F r.entry.left r.entry.right r.entry.p r.entry.q,
      ∃ a ∈ tailSet F r.entry.left, ∃ b ∈ tailSet F r.entry.right, x = a+b) ∧
    (∀ x ∈ Set.Icc (eval r.lower) (eval r.upper),
      x-r.center ∈ J F r.entry.left r.entry.right r.entry.p r.entry.q) ∧
    eval (backgroundValue F) ≤ eval r.lower ∧
    ∀ l u, Admissible F r.entry.left l → Admissible F r.entry.right u →
      ∀ i : ℤ, i ≠ 0 → localValue (glueAt r.core.center l u) i ≤ eval r.lower := by
  refine ⟨h.toCovered.sumset,?_,Certificate.background h.core,?_⟩
  · intro x hx
    have hi := h.inside hx
    rw [h.ends.1,h.ends.2] at hi
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  · intro l u hl hu
    exact Certificate.noncentral h.core l u (admissible_parent h.left hl)
      (admissible_parent h.right hu)

theorem Sound.centered (h : r.Sound) {x : ℝ} (hx : x ∈ Set.Icc (eval r.lower) (eval r.upper)) :
    ∃ z, Centered F z x := by
  obtain ⟨a,⟨l,hl,rfl⟩,b,⟨u,hu,rfl⟩,he⟩ := h.fill x (h.inside hx)
  exact ⟨_, Certificate.centered h.core l u (admissible_parent h.left hl)
    (admissible_parent h.right hu) hx.1 he.symm⟩

theorem Sound.both (h : r.Sound) {x : ℝ} (hx : x ∈ Set.Icc (eval r.lower) (eval r.upper)) :
    x ∈ lagrangeSpectrum ∩ markovSpectrum := by
  obtain ⟨z,hz⟩ := h.centered hx
  exact hz.both (background_bound F) ((Certificate.background h.core).trans hx.1)

end Row

/-- Check each row once, even when two different chains use it. -/
structure Family (F : Language) where
  table : Table F
  rows : List (Row F)

namespace Family

def rowsCheck (f : Family F) : Bool := f.rows.all (Row.check f.table)

def check (f : Family F) (cells : Cells) : Bool := f.table.check cells && f.rowsCheck

theorem sound {f : Family F} {cells : Cells} (h : f.check cells = true) :
    ∀ r ∈ f.rows, r.Sound := by
  obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp h
  exact fun r hm => Row.sound (Table.verified ht) (List.all_eq_true.mp hr r hm)

end Family

def chain (lo hi : Number F) (rows : List (Row F)) : Bool :=
  FiniteCover.check Row.interval le (fun _ => true) lo hi rows

theorem chain_sound {lo hi : Number F} {rows : List (Row F)}
    (hs : ∀ r ∈ rows, r.Sound) (hc : chain lo hi rows = true)
    {x : ℝ} (hx : x ∈ Set.Icc (eval lo) (eval hi)) :
    (∃ z, Centered F z x) ∧ x ∈ lagrangeSpectrum ∩ markovSpectrum := by
  obtain ⟨r,hr,_,hm⟩ := FiniteCover.check_sound _ _ _ eval le_sound _ _ _ hc x hx
  exact ⟨(hs r hr).centered hm,(hs r hr).both hm⟩

end Intervals
