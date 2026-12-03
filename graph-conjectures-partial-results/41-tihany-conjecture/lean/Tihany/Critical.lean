import Tihany.Defs

namespace Tihany.Solution

variable {n k : Nat} {G : FinGraph n}

/-- Membership in the induced subgraph after deleting a specified vertex. -/
def withoutVertex (S : Fin n → Bool) (v x : Fin n) := S x && decide (x ≠ v)

/-- Critical at threshold k+1: deleting any vertex allows a k-coloring. -/
def CriticalOn (G : FinGraph n) (S : Fin n → Bool) (k : Nat) : Prop :=
  ¬ G.HasColoringOn S k ∧ ∀ v, S v = true → G.HasColoringOn (withoutVertex S v) k

private def listed (L : List (Fin n)) (x : Fin n) := decide (x ∈ L)

private theorem shrink (L : List (Fin n)) (h : ¬ G.HasColoringOn (listed L) k) :
    ∃ S, CriticalOn G S k := by
  classical
  by_cases all : ∀ v, listed L v = true → G.HasColoringOn (withoutVertex (listed L) v) k
  · exact ⟨_, h, all⟩
  · simp only [Classical.not_forall] at all
    obtain ⟨v,hv,bad⟩ := all
    let D := L.filter (· != v)
    have eq : listed D = withoutVertex (listed L) v := by
      funext x
      by_cases h : x = v <;> simp [D, listed, withoutVertex, h]
    have dec : D.length < L.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨v, by simpa [listed] using hv, by simp⟩
    exact shrink D (eq ▸ bad)
termination_by L.length
decreasing_by exact dec

theorem exists_critical_on (G : FinGraph n) (h : G.ChromaticAtLeast (k+1)) :
    ∃ S, CriticalOn G S k := by
  apply shrink (List.finRange n)
  intro ⟨col, proper⟩
  let inc (x : Fin n) : {x // listed (List.finRange n) x = true} :=
    ⟨x, by simp [listed, List.mem_finRange]⟩
  exact h k (by omega) ⟨fun x => col (inc x), fun x y e => proper (inc x) (inc y) e⟩

/-- Each color in a coloring after deleting v occurs on a neighbor of v. -/
theorem critical_neighbor_colors {S : Fin n → Bool} (crit : CriticalOn G S k)
    (v : Fin n) (col : {x // withoutVertex S v x = true} → Fin k)
    (proper : ∀ x y, G.adj x.val y.val = true → col x ≠ col y) (j : Fin k) :
    ∃ x, col x = j ∧ G.adj v x.val = true := by
  classical
  apply Classical.byContradiction
  intro none
  apply crit.1
  let other (x : {x // S x = true}) (h : x.val ≠ v) : {x // withoutVertex S v x = true} :=
    ⟨x.val, by simp [withoutVertex,x.property,h]⟩
  refine ⟨fun x => if h : x.val = v then j else col (other x h), ?_⟩
  intro x y e
  by_cases a : x.val = v <;> by_cases b : y.val = v <;> simp only [a,b,dite_true,dite_false]
  · simp [a,b,G.loopless] at e
  · exact fun eq => none ⟨other y b,eq.symm,a ▸ e⟩
  · exact fun eq => none ⟨other x a,eq,by change G.adj v x.val = true; rw [G.symm, ← b]; exact e⟩
  · exact proper _ _ e

/-- Minimum degree at least k, expressed by k distinct neighbors inside S. -/
theorem critical_min_degree {S : Fin n → Bool} (crit : CriticalOn G S k)
    (v : Fin n) (hv : S v = true) :
    ∃ f : Fin k → Fin n, (∀ i, S (f i) = true ∧ G.adj v (f i) = true) ∧
      ∀ i j, i ≠ j → f i ≠ f j := by
  rcases crit.2 v hv with ⟨col,proper⟩
  have rep := critical_neighbor_colors crit v col proper
  refine ⟨fun j => (rep j).choose.val, fun j => ⟨?_, (rep j).choose_spec.2⟩, ?_⟩
  · have h := (rep j).choose.property
    exact (Bool.and_eq_true_iff.mp h).1
  · intro i j ne eq
    exact ne ((rep i).choose_spec.1.symm.trans
      ((congrArg col (Subtype.ext eq)).trans (rep j).choose_spec.1))

theorem critical_coloring {S : Fin n → Bool} (crit : CriticalOn G S k) :
    G.HasColoringOn S (k+1) := by
  classical
  by_cases empty : ¬ ∃ v, S v = true
  · exact ⟨fun x => False.elim (empty ⟨x.val,x.property⟩),
      fun x => False.elim (empty ⟨x.val,x.property⟩)⟩
  obtain ⟨v,hv⟩ := Classical.not_not.mp empty
  rcases crit.2 v hv with ⟨col,proper⟩
  let other (x : {x // S x = true}) (h : x.val ≠ v) : {x // withoutVertex S v x = true} :=
    ⟨x.val, by simp [withoutVertex,x.property,h]⟩
  refine ⟨fun x => if h : x.val = v then Fin.last k else (col (other x h)).castSucc, ?_⟩
  intro x y e
  by_cases a : x.val = v <;> by_cases b : y.val = v <;> simp only [a,b,dite_true,dite_false]
  · simp [a,b,G.loopless] at e
  · exact Fin.ne_of_gt (Fin.castSucc_lt_last _)
  · exact Fin.ne_of_lt (Fin.castSucc_lt_last _)
  · exact fun eq => proper _ _ e (Fin.ext (congrArg (Fin.val (n := k+1)) eq))

private def transpose (a b z : Fin k) : Fin k :=
  if z = a then b else if z = b then a else z

private theorem transpose_involution (a b z : Fin k) : transpose a b (transpose a b z) = z := by
  by_cases za : z = a <;> by_cases zb : z = b <;> by_cases ab : a = b <;>
    simp_all [transpose]

/-- After deleting any one vertex, every partition into two nonempty sides
    has a crossing edge. Together with the minimum-degree bound this gives
    2-connectivity for critical subgraphs of chromatic number at least 3. -/
theorem critical_no_cut {S : Fin n → Bool} (crit : CriticalOn G S k)
    (w : Fin n) (hw : S w = true) (P : Fin n → Bool)
    (left : ∃ x, S x = true ∧ x ≠ w ∧ P x = true)
    (right : ∃ y, S y = true ∧ y ≠ w ∧ P y = false) :
    ∃ x y, S x = true ∧ S y = true ∧ x ≠ w ∧ y ≠ w ∧
      P x = true ∧ P y = false ∧ G.adj x y = true := by
  classical
  obtain ⟨a,ha,aw,pa⟩ := left
  obtain ⟨b,hb,bw,pb⟩ := right
  obtain ⟨l,hl⟩ := crit.2 b hb
  obtain ⟨r,hr⟩ := crit.2 a ha
  let wl : {x // withoutVertex S b x = true} := ⟨w, by simp [withoutVertex,hw,Ne.symm bw]⟩
  let wr : {x // withoutVertex S a x = true} := ⟨w, by simp [withoutVertex,hw,Ne.symm aw]⟩
  let swap := transpose (r wr) (l wl)
  have align : swap (r wr) = l wl := by simp [swap,transpose]
  have inject (u v : Fin k) (eq : swap u = swap v) : u = v := by
    simpa [swap,transpose_involution] using congrArg swap eq
  let useL (x : Fin n) := x = w ∨ P x = true
  have leftOK (x : {x // S x = true}) (h : useL x.val) : withoutVertex S b x.val = true := by
    have ne : x.val ≠ b := by
      intro e
      rcases h with h|h
      · exact bw (e.symm.trans h)
      · simp [e, pb] at h
    simp [withoutVertex,x.property,ne]
  have rightOK (x : {x // S x = true}) (h : ¬useL x.val) : withoutVertex S a x.val = true := by
    have ne : x.val ≠ a := fun e => h (Or.inr (e ▸ pa))
    simp [withoutVertex,x.property,ne]
  apply Classical.byContradiction
  intro none
  have across (x y : {x // S x = true}) (hx : useL x.val) (hy : ¬useL y.val)
      (e : G.adj x.val y.val = true) :
      l ⟨x.val,leftOK x hx⟩ ≠ swap (r ⟨y.val,rightOK y hy⟩) := by
    by_cases xw : x.val = w
    · have same : (⟨x.val,leftOK x hx⟩ : {x // withoutVertex S b x = true}) = wl :=
        Subtype.ext xw
      rw [same, ← align]
      exact fun eq => hr wr _ (by change G.adj w y.val = true; simpa [xw] using e) (inject _ _ eq)
    · have py : P y.val = false := by cases h : P y.val <;> simp_all [useL]
      exact False.elim (none ⟨x.val,y.val,x.property,y.property,xw,fun h => hy (Or.inl h),
        hx.resolve_left xw,py,e⟩)
  refine crit.1 ⟨fun x => if h : useL x.val then l ⟨x.val,leftOK x h⟩
    else swap (r ⟨x.val,rightOK x h⟩), ?_⟩
  intro x y e
  by_cases a : useL x.val <;> by_cases b : useL y.val <;> simp only [a,b,dite_true,dite_false]
  · exact hl _ _ e
  · exact across x y a b e
  · exact Ne.symm (across y x b a (G.symm _ _ ▸ e))
  · exact fun eq => hr _ _ e (inject _ _ eq)

/-- Only the exact chromatic threshold can fail. Choose a minimal induced
    subgraph needing s+1 colors and use disjoint palettes on the two sides. -/
theorem split_with_extra_color (G : FinGraph n) (s t : Nat)
    (h : G.ChromaticAtLeast ((s+1)+t)) : G.IsTihanySplittable (s+1) t := by
  classical
  obtain ⟨S,crit⟩ := exists_critical_on (k := s) G (fun c hc => h c (by omega))
  obtain ⟨a,ha⟩ := critical_coloring crit
  refine ⟨S,?_,?_⟩
  · intro c hc ⟨col,proper⟩
    exact crit.1 ⟨fun x => (col x).castLE (by omega), fun x y e eq =>
      proper x y e (Fin.ext (congrArg (Fin.val (n := s)) eq))⟩
  · intro c hc ⟨b,hb⟩
    let total (x : Fin n) : Fin ((s+1)+c) := if hx : S x = true then
      ⟨(a ⟨x,hx⟩).val,by have := (a ⟨x,hx⟩).isLt; omega⟩ else
      ⟨(s+1)+(b ⟨x,by simpa using hx⟩).val,by have := (b ⟨x,by simpa using hx⟩).isLt; omega⟩
    apply h ((s+1)+c) (by omega)
    refine ⟨total,fun x y e eq => ?_⟩
    have v := congrArg (Fin.val (n := (s+1)+c)) eq
    by_cases hx : S x = true <;> by_cases hy : S y = true <;>
      simp [total,hx,hy] at v
    · exact ha _ _ e (Fin.ext v)
    · have := (a ⟨x,hx⟩).isLt
      omega
    · have := (a ⟨y,hy⟩).isLt
      omega
    · exact hb ⟨x,by simpa using hx⟩ ⟨y,by simpa using hy⟩ e (Fin.ext v)

end Tihany.Solution
