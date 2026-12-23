import Spectrum.Bounds

/-! Attainment of the one-sided extrema in the two suffix automata.
At each step take the largest legal digit for a minimum, or the
smallest for a maximum. The order is reversed after a single digit. -/
namespace Spectrum.Greedy
open Berstein HallRay.ContinuedFraction ClosedTable.Exact
variable (F : Language)

abbrev Node := State × Bool

def digit (q : Node) : PartialQuotient :=
  if q.2 then
    if F = .extended ∧ q.1.val = 8 then ⟨2,by decide⟩ else ⟨1,by decide⟩
  else
    if q.1.val = 4 then ⟨2,by decide⟩ else ⟨3,by decide⟩

def next (q : Node) : Node :=
  ⟨(step F q.1 (digit F q).val).getD 0,!q.2⟩

def goal (q : Node) : Number F := if q.2 then upper F q.1 else lower F q.1

def check (q : Node) : Bool :=
  decide ((digit F q).val ≤ 3 ∧ step F q.1 (digit F q).val = some (next F q).1 ∧
    mul (goal F q) (add (ofRat (digit F q).val) (goal F (next F q))) = ofRat 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem checked (q : Node) : check F q = true := by
  have h : ∀ i : State, check F (i,false) && check F (i,true) := by
    cases F <;> decide +kernel
  rcases q with ⟨i,b⟩
  cases b
  · exact (Bool.and_eq_true_iff.mp (h i)).1
  · exact (Bool.and_eq_true_iff.mp (h i)).2

theorem step_ok (q : Node) :
    (digit F q).val ≤ 3 ∧ step F q.1 (digit F q).val = some (next F q).1 ∧
    1/((digit F q).val+eval (goal F (next F q))) = eval (goal F q) := by
  have h := checked F q
  simp only [check,decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,?_⟩
  have he := congrArg eval h.2.2
  simp only [eval_mul,eval_add,eval_ofRat,Rat.cast_natCast,Rat.cast_one] at he
  rw [one_div]
  exact inv_eq_of_mul_eq_one_left he

theorem mem (q : Node) : eval (goal F q) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := unit F q.1
  unfold goal
  split
  · exact ⟨h.1.trans h.2.1.le,h.2.2⟩
  · exact ⟨h.1,h.2.1.le.trans h.2.2⟩

def path (q : Node) : ℕ → Node
  | 0 => q
  | n+1 => next F (path q n)

def sequence (q : Node) (n : ℕ) := digit F (path F q n)

theorem value_eq (q : Node) : value 0 (sequence F q) = eval (goal F q) := by
  let f := fun t => eval (goal F t)
  have h := CFInvariant.value_mem f f
    (fun s d t => d = digit F s ∧ t = next F s)
    (fun _ => le_rfl) (fun t => (mem F t).1) (fun t => (mem F t).2)
    (by
      rintro s d t ⟨rfl,rfl⟩ x hx
      rw [le_antisymm hx.2 hx.1]
      unfold f
      rw [(step_ok F s).2.2]
      exact ⟨le_rfl,le_rfl⟩)
    (path F q) (sequence F q) (fun n => ⟨rfl,rfl⟩)
  exact le_antisymm h.2 h.1

theorem follows (q : Node) (n : ℕ) :
    afterWord F q.1 ((List.range n).map (sequence F q)) = some (path F q n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,afterWord_append,ih]
    simp only [List.map_cons,List.map_nil,Option.bind_some,afterWord,sequence,
      (step_ok F (path F q n)).2.1,path]

def prepend (w : Word) (u : ℕ → PartialQuotient) (n : ℕ) : PartialQuotient :=
  if h : n < w.length then w[n] else u (n-w.length)

theorem suffix (w : Word) (u : ℕ → PartialQuotient) (n : ℕ) :
    prepend w u (w.length+n) = u n := by
  simp [prepend]

theorem prefix_eq (w : Word) (u : ℕ → PartialQuotient) :
    (List.range w.length).map (prepend w u) = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [prepend,hi]

theorem longer (w : Word) (u : ℕ → PartialQuotient) (n : ℕ) :
    (List.range (w.length+n)).map (prepend w u) = w ++ (List.range n).map u := by
  induction n with
  | zero => simp [prefix_eq]
  | succ n ih =>
    rw [← Nat.add_assoc,List.range_succ,List.map_append,ih,List.range_succ,List.map_append]
    simp [suffix]

theorem realizes (w : Word) (s : State) (hw : afterWord F 0 w = some s) (b : Bool) :
    ∃ u, Admissible F w u ∧
      value 0 (fun k => u (w.length+k)) = eval (goal F (s,b)) := by
  let v := sequence F (s,b)
  let u := prepend w v
  refine ⟨u,⟨prefix_eq w v,?_,?_⟩,?_⟩
  · intro n
    dsimp only [u]
    rw [suffix]
    exact (step_ok F _).1
  · apply all_prefixes_accepted_avoids
    intro n
    by_cases hn : w.length ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      unfold u v
      rw [longer,afterWord_append,hw,Option.bind_some]
      exact (follows F (s,b) m) ▸ by simp
    · have he : (List.range n).map u = w.take n := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _
        have hi' : i < w.length := by simp at hi; omega
        simp [u,prepend,hi']
      rw [he]
      exact afterWord_take_ne_none F _ _ (by rw [hw]; simp) n
  · simp only [u,suffix]
    exact value_eq F (s,b)

end Spectrum.Greedy
