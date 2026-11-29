import TreePacking.Paths

namespace TreePacking.HalfPacking

/-- Every edge touches the chosen centre. Includes the singleton star. -/
def Star {k} (t : FinGraph k) := ∃ c, ∀ u v, t.adj u v = true → u = c ∨ v = c

/-- One step embeds a tree and the smaller threshold graph with disjoint edges. -/
structure Step {k} (t : FinGraph k) where
  top : Fin k → Fin k
  rest : Fin (k-2) → Fin k
  topInj : ∀ u v, top u = top v → u = v
  restInj : ∀ x y, rest x = rest y → x = y
  topEdge : ∀ u v, t.adj u v = true → k-1 ≤ (top u).val + (top v).val
  restEdge : ∀ x y, k-3 ≤ x.val + y.val → k-1 ≤ (rest x).val + (rest y).val
  disjoint : ∀ u v x y, t.adj u v = true → k-3 ≤ x.val + y.val →
    top u = rest x → top v ≠ rest y

private def swap (a b x : Nat) := if x=a then b else if x=b then a else x

private theorem swap_inv (a b x) : swap a b (swap a b x) = x := by
  unfold swap; split <;> split <;> simp_all [eq_comm] <;> split <;> simp_all

theorem starStep {k} {t : FinGraph k} (hs : Star t) : Nonempty (Step t) := by
  obtain ⟨c,h⟩ := hs
  let f (u : Fin k) : Fin k := ⟨swap c.val (k-1) u.val, by
    have := c.isLt; unfold swap; split <;> (first | omega | split <;> omega)⟩
  have center : (f c).val = k-1 := by simp [f,swap]
  refine ⟨⟨f,(fun x => ⟨x.val+1,by omega⟩),?_,?_,?_,?_,?_⟩⟩
  · intro u v he
    have := congrArg (fun x : Fin k => swap c.val (k-1) x.val) he
    exact Fin.ext (by simpa [f,swap_inv] using this)
  · intro x y h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro u v e; rcases h u v e with rfl | rfl <;> omega
  · intro x y h; dsimp; omega
  · intro u v x y e _ ex ey
    have hx := congrArg Fin.val ex; have hy := congrArg Fin.val ey
    dsimp only at hx hy
    rcases h u v e with rfl | rfl <;> omega

theorem pathStep {k} {t : FinGraph k} (ht : t.IsTree) (hl : t.leafCount ≤ 2) :
    Nonempty (Step t) := by
  obtain ⟨p,b,inj,edges⟩ := Paths.pathOrder ht hl
  let f (u : Fin k) : Fin k := ⟨Paths.zig k (p u),Paths.zigBound (b u)⟩
  have sums u v (e : t.adj u v = true) :
      k-1 ≤ (f u).val + (f v).val ∧ (f u).val + (f v).val ≤ k := by
    rcases edges u v e with h | h
    · have he := Paths.zigSum (k:=k) (x:=p u) (by have := b v; omega)
      simpa [f,h] using he
    · have he := Paths.zigSum (k:=k) (x:=p v) (by have := b u; omega)
      simpa [f,h,Nat.add_comm (Paths.zig k (p v))] using he
  refine ⟨⟨f,(fun x => ⟨x.val+2,by omega⟩),?_,?_,fun u v e => (sums u v e).1,?_,?_⟩⟩
  · intro u v he; exact inj u v (Paths.zigInj (b u) (b v) (congrArg Fin.val he))
  · intro x y he; exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · intro x y h; dsimp; omega
  · intro u v x y e h ex ey
    have := (sums u v e).2
    rw [ex,ey] at this; dsimp at this; omega

def Active (k i : Nat) := i+1 ≤ k ∧ (i+1)%2 = k%2

structure Packed {n} (T : (i : Fin n) → FinGraph (i.val+1)) (k : Nat) where
  f : ∀ i : Fin n, Active k i → Fin (i.val+1) → Fin k
  inj : ∀ i hi u v, f i hi u = f i hi v → u = v
  edge : ∀ i hi u v, (T i).adj u v = true → k-1 ≤ (f i hi u).val + (f i hi v).val
  sep : ∀ i hi j hj u v x y, i ≠ j → (T i).adj u v = true → (T j).adj x y = true →
    f i hi u = f j hj x → f i hi v ≠ f j hj y

private theorem castEq {m n} (h : m=n) {a b : Fin m} : a.cast h = b.cast h ↔ a=b := by
  subst n; rfl

theorem extend {n k} {T : (i : Fin n) → FinGraph (i.val+1)}
    (z : k≠0) (le : k≤n) (atTop : ∀ i : Fin n, i.val+1=k → Nonempty (Step (T i)))
    (prev : Packed T (k-2)) : Nonempty (Packed T k) := by
  classical
  let top : Fin n := ⟨k-1,by omega⟩
  have size : top.val+1 = k := by dsimp [top]; omega
  obtain ⟨s⟩ := atTop top size
  have small (i : Fin n) (hi : Active k i) (ne : i ≠ top) : Active (k-2) i := by
    have neq : i.val ≠ top.val := fun h => ne (Fin.ext h)
    unfold Active at *; omega
  let f (i : Fin n) (hi : Active k i) (u : Fin (i.val+1)) : Fin k :=
    if e : i = top then (s.top (u.cast (by rw [e]))).cast size
    else (s.rest ((prev.f i (small i hi e) u).cast (by omega))).cast size
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i hi u v eq
    by_cases e : i = top
    · subst i; exact s.topInj _ _ (by simpa [f,castEq] using eq)
    · simp [f,e,castEq] at eq
      exact prev.inj i _ u v (s.restInj _ _ eq)
  · intro i hi u v edge
    by_cases e : i = top
    · subst i; simpa [f,size] using s.topEdge _ _ edge
    · have h := prev.edge i (small i hi e) _ _ edge
      have r := s.restEdge ((prev.f i _ u).cast (by omega)) ((prev.f i _ v).cast (by omega)) (by simp only [Fin.val_cast]; omega)
      simpa [f,e,size] using r
  · intro i hi j hj u v x y ne eu ex eq eq'
    by_cases ei : i=top <;> by_cases ej : j=top
    · exact ne (ei.trans ej.symm)
    · subst i; simp [f,ej,castEq] at eq eq'
      have h := prev.edge j (small j hj ej) _ _ ex
      exact s.disjoint _ _ _ _ eu (by omega) eq eq'
    · subst j; simp [f,ei,castEq] at eq eq'
      have h := prev.edge i (small i hi ei) _ _ eu
      exact s.disjoint _ _ _ _ ex (by omega) eq.symm eq'.symm
    · simp [f,ei,ej,castEq] at eq eq'
      exact prev.sep i _ j _ _ _ _ _ ne eu ex (s.restInj _ _ eq)
        (s.restInj _ _ eq')

private theorem packed {n} (T : (i : Fin n) → FinGraph (i.val+1))
    (steps : ∀ i, Nonempty (Step (T i))) (k : Nat) (le : k ≤ n) : Nonempty (Packed T k) := by
  classical
  by_cases z : k=0
  · subst k
    have abs (i : Fin n) : ¬Active 0 i := by simp [Active]
    exact ⟨⟨fun i h => False.elim (abs i h),fun i h => False.elim (abs i h),
      fun i h => False.elim (abs i h),fun i h => False.elim (abs i h)⟩⟩
  obtain ⟨prev⟩ := packed T steps (k-2) (by omega)
  exact extend z le (fun i _ => steps i) prev
termination_by k

/-- Combine the two parity packings by reversing the smaller half. -/
theorem merge {n} {T : (i : Fin n) → FinGraph (i.val+1)}
    (a : Packed T n) (b : Packed T (n-1)) : PacksIntoKn T := by
  classical
  have other (i : Fin n) (h : ¬Active n i) : Active (n-1) i := by unfold Active at *; omega
  let f (i : Fin n) (u : Fin (i.val+1)) : Fin n := if h : Active n i then a.f i h u
    else ⟨n-2-(b.f i (other i h) u).val,by omega⟩
  refine ⟨f,?_,?_⟩
  · intro i u v eq
    by_cases h : Active n i
    · exact a.inj i h _ _ (by simpa [f,h] using eq)
    · have e := congrArg Fin.val eq; simp [f,h] at e
      apply b.inj i (other i h); apply Fin.ext; omega
  · have sep (i j : Fin n) (u v x y) (ne : i ≠ j) (eu : (T i).adj u v = true)
        (ex : (T j).adj x y = true) : f i u = f j x → f i v ≠ f j y := by
      intro e d
      by_cases hi : Active n i <;> by_cases hj : Active n j
      · exact a.sep i hi j hj _ _ _ _ ne eu ex (by simpa [f,hi,hj] using e) (by simpa [f,hi,hj] using d)
      all_goals
        have e' := congrArg Fin.val e
        have d' := congrArg Fin.val d
        simp [f,hi,hj] at e' d'
      · have := a.edge i hi _ _ eu; have := b.edge j (other j hj) _ _ ex; omega
      · have := b.edge i (other i hi) _ _ eu; have := a.edge j hj _ _ ex; omega
      · exact b.sep i _ j _ _ _ _ _ ne eu ex (Fin.ext (by omega)) (Fin.ext (by omega))
    intro i j u v x y ne eu ex clash
    rcases clash with ⟨e,d⟩ | ⟨e,d⟩
    · exact sep _ _ _ _ _ _ ne eu ex e d
    · exact sep _ _ _ _ _ _ ne eu (by rwa [(T j).symm]) e d

theorem ofSteps {n} (T : (i : Fin n) → FinGraph (i.val+1)) (steps : ∀ i, Nonempty (Step (T i))) :
    PacksIntoKn T := by
  classical
  obtain ⟨a⟩ := packed T steps n (by omega)
  obtain ⟨b⟩ := packed T steps (n-1) (by omega)
  exact merge a b

theorem pathsAndStars {n} (T : (i : Fin n) → FinGraph (i.val+1))
    (h : ∀ i, (T i).IsTree ∧ ((T i).leafCount ≤ 2 ∨ Star (T i))) : PacksIntoKn T := by
  apply ofSteps
  intro i
  rcases (h i).2 with p | s
  · exact pathStep (h i).1 p
  · exact starStep s

end TreePacking.HalfPacking
