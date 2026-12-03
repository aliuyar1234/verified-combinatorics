import GallaiPath.Triangle

namespace GallaiPath.Solution

open FinGraph

def endPair {α : Type} (a b u v : α) := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

/-- The three unordered edges of a triangle. -/
def TriangleEdge {α : Type} (a b c u v : α) : Prop :=
  endPair a b u v ∨ endPair b c u v ∨ endPair c a u v

def edgeIndicator {n : Nat} (u v x y : Fin n) : Nat :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0

theorem edgeIndicator_symm {n} (u v x y : Fin n) :
    edgeIndicator u v x y = edgeIndicator u v y x := by
  unfold edgeIndicator
  grind

theorem pathUsesEdge_iff_stepSum_pos {n} (u v : Fin n) (p : List (Fin n)) :
    PathUsesEdge p u v ↔ 0 < stepSum (edgeIndicator u v) p := by
  induction p with
  | nil => simp [PathUsesEdge, stepSum]
  | cons a p ih =>
    cases p with
    | nil => simp [PathUsesEdge, stepSum]
    | cons b p =>
      simp only [PathUsesEdge, stepSum, edgeIndicator] at *
      split <;> grind

theorem pathUsesEdge_mem {n} {u v : Fin n} (p : List (Fin n))
    (h : PathUsesEdge p u v) : u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => contradiction
    | cons b p =>
      change (_ ∨ _) ∨ _ at h
      grind

private theorem count_le_one {n} (u v : Fin n) (p : List (Fin n)) (hd : p.Nodup) :
    stepSum (edgeIndicator u v) p ≤ 1 := by
  induction p with
  | nil => simp [stepSum]
  | cons a p ih =>
    cases p with
    | nil => simp [stepSum]
    | cons b p =>
      have ⟨ha,ht⟩ := List.nodup_cons.mp hd
      have bound := ih ht
      rw [stepSum]
      change (if _ then 1 else 0) + stepSum (edgeIndicator u v) (b :: p) ≤ 1
      split
      · rename_i h
        have hz : ¬PathUsesEdge (b :: p) u v := fun hu => by
          have := pathUsesEdge_mem _ hu
          grind
        have := mt (pathUsesEdge_iff_stepSum_pos u v (b :: p)).mpr hz
        omega
      · simpa using bound

theorem chainAdj_iff_used_edges {n} (G : FinGraph n) (p : List (Fin n)) :
    G.ChainAdj p ↔ ∀ u v, PathUsesEdge p u v → G.adj u v = true := by
  induction p with
  | nil => simp [ChainAdj, PathUsesEdge]
  | cons a p ih =>
    cases p with
    | nil => simp [ChainAdj, PathUsesEdge]
    | cons b p =>
      simp only [ChainAdj, PathUsesEdge, ih]
      have := G.symm a b
      grind

private theorem uses_at {n} (l : List (Fin n)) (x y : Fin n) (r : List (Fin n)) :
    PathUsesEdge (l ++ x :: y :: r) x y := by
  induction l with
  | nil => exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  | cons a l ih =>
    cases l with
    | nil => exact Or.inr ih
    | cons b l => exact Or.inr ih

private theorem triangle_weight {n} (a b c u v : Fin n) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    edgeIndicator u v a b + edgeIndicator u v b c + edgeIndicator u v c a =
    (by classical exact if TriangleEdge a b c u v then 1 else 0) := by
  classical
  unfold edgeIndicator TriangleEdge endPair
  grind

private theorem replacePath {n m} {G H : FinGraph n} {P : Fin m → List (Fin n)}
    (i : Fin m) (r s : List (Fin n)) (hP : ∀ j, G.IsSimplePath (P j))
    (cover : ∀ u v, G.adj u v = true → ∃ j, PathUsesEdge (P j) u v)
    (unique : ∀ j k u v, PathUsesEdge (P j) u v → PathUsesEdge (P k) u v → j = k)
    (hr : H.IsSimplePath r) (hs : H.IsSimplePath s)
    (mono : ∀ u v, G.adj u v = true → H.adj u v = true)
    (partition : ∀ u v, (PathUsesEdge r u v ∨ PathUsesEdge s u v) ↔
      PathUsesEdge (P i) u v ∨ (H.adj u v = true ∧ G.adj u v = false))
    (disj : ∀ u v, PathUsesEdge r u v → ¬PathUsesEdge s u v) :
    H.HasPathDecomp (m+1) := by
  classical
  let Q (j : Fin m) := if j = i then s else P j
  let D : Fin (m+1) → List (Fin n) := Fin.cases r Q
  have old (j : Fin m) (u v) := (chainAdj_iff_used_edges G (P j)).mp (hP j).2 u v
  have clash (j : Fin m) (u v) (hp : PathUsesEdge (P j) u v)
      (h : PathUsesEdge r u v ∨ PathUsesEdge s u v) : j = i := by
    have := (partition u v).mp h
    have := old j u v hp
    grind
  refine ⟨m+1,D,Nat.le_refl _,?_,?_,?_⟩
  · intro j
    induction j using Fin.cases with
    | zero => exact hr
    | succ j =>
      change H.IsSimplePath (if j = i then s else P j)
      split
      · exact hs
      · exact ⟨(hP j).1,(chainAdj_iff_used_edges H _).mpr (fun u v h => mono _ _ (old j u v h))⟩
  · intro u v huv
    have useNew (h : PathUsesEdge (P i) u v ∨ (H.adj u v = true ∧ G.adj u v = false)) :
        ∃ j, PathUsesEdge (D j) u v := by
      rcases (partition u v).mpr h with h | h
      · exact ⟨0,h⟩
      · exact ⟨i.succ,by simpa [D,Q] using h⟩
    cases hG : G.adj u v with
    | false => exact useNew (.inr ⟨huv,hG⟩)
    | true =>
      obtain ⟨j,hj⟩ := cover u v hG
      by_cases eq : j = i
      · exact useNew (.inl (eq ▸ hj))
      · exact ⟨j.succ,by simpa [D,Q,eq] using hj⟩
  · intro j k
    induction j using Fin.cases <;> induction k using Fin.cases <;>
      simp only [D,Q,Fin.cases_zero,Fin.cases_succ] <;> intros <;>
      grind

/-- Adding an edge-disjoint triangle that touches an existing edge costs at most
    one more simple path. All three triangle vertices may already be in use. -/
theorem absorb_triangle {n k} {G H : FinGraph n} {a b c : Fin n}
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (fresh : ∀ u v, TriangleEdge a b c u v → G.adj u v = false)
    (union : ∀ u v, H.adj u v = true ↔ G.adj u v = true ∨ TriangleEdge a b c u v)
    (touch : ∃ x ∈ [a,b,c], ∃ y, G.adj x y = true)
    (decomp : G.HasPathDecomp k) : H.HasPathDecomp (k+1) := by
  classical
  obtain ⟨m,P,hm,hp,cover,unique⟩ := decomp
  obtain ⟨x,hx,y,xy⟩ := touch
  obtain ⟨i,hi⟩ := cover x y xy
  have old := (chainAdj_iff_used_edges G _).mp (hp i).2
  have disjoint : ∀ l u v r, P i = l ++ u :: v :: r →
      u ∈ [a,b,c] → v ∈ [a,b,c] → False := by
    intro l u v r eq hu hv
    have edge := old u v (eq ▸ uses_at l u v r)
    have ne : u ≠ v := fun e => by subst v; simp [G.loopless] at edge
    have tr : TriangleEdge a b c u v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      unfold TriangleEdge endPair
      grind
    grind
  obtain ⟨r,s,hr,hs,weights⟩ := path_triangle_split (hp i).1 ab bc ca
    ⟨x,(pathUsesEdge_mem _ hi).1,hx⟩ disjoint
  have weights' (u v) := weights (edgeIndicator u v) (edgeIndicator_symm u v)
  have partition (u v) : (PathUsesEdge r u v ∨ PathUsesEdge s u v) ↔
      PathUsesEdge (P i) u v ∨ (H.adj u v = true ∧ G.adj u v = false) := by
    have h := weights' u v
    have ht := triangle_weight a b c u v ab bc ca
    have hu := union u v
    have hf := fresh u v
    simp only [pathUsesEdge_iff_stepSum_pos]
    split at ht <;> grind
  have valid (p : List (Fin n)) (nd : p.Nodup)
      (inc : ∀ u v, PathUsesEdge p u v → PathUsesEdge r u v ∨ PathUsesEdge s u v) :
      H.IsSimplePath p := by
    refine ⟨nd,(chainAdj_iff_used_edges H _).mpr ?_⟩
    intro u v h
    rcases (partition u v).mp (inc u v h) with h | h
    · exact (union u v).mpr (.inl (old u v h))
    · exact h.1
  have disj (u v) : PathUsesEdge r u v → ¬PathUsesEdge s u v := by
    have h := weights' u v
    have ht := triangle_weight a b c u v ab bc ca
    have bound := count_le_one u v _ (hp i).1
    have hf := fresh u v
    have ho := old u v
    simp only [pathUsesEdge_iff_stepSum_pos] at ho ⊢
    split at ht <;> grind
  obtain ⟨d,F,hle,rest⟩ := replacePath i r s hp cover unique
    (valid r hr (fun _ _ => Or.inl)) (valid s hs (fun _ _ => Or.inr))
    (fun u v h => (union u v).mpr (.inl h)) partition disj
  exact ⟨d,F,by omega,rest⟩

end GallaiPath.Solution
