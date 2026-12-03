import GallaiPath.Absorption

namespace GallaiPath.Solution

/-- The vertex list goes around the cycle once without repeating its root. -/
structure SimpleCycle (n : Nat) where
  vertices : List (Fin n)
  distinct : vertices.Nodup
  size : 3 ≤ vertices.length

private def around {α} (w : α → α → Nat) : List α → Nat
  | [] => 0
  | a :: t => stepSum w (a :: (t ++ [a]))

def SimpleCycle.edge {n} (s : SimpleCycle n) (u v : Fin n) : Prop :=
  0 < around (edgeIndicator u v) s.vertices

private theorem rotateSum {α} (w : α → α → Nat) (left right : List α) :
    around w (left ++ right) = around w (right ++ left) := by
  cases left with
  | nil => simp
  | cons a l =>
    cases right with
    | nil => simp
    | cons b r =>
      have h := stepSum_cut w (a :: l) b (r ++ [a])
      have g := stepSum_cut w (b :: r) a (l ++ [b])
      simp only [List.cons_append] at h g
      simp only [List.cons_append,around,List.append_assoc]
      simpa [Nat.add_comm] using h.trans ((Nat.add_comm ..).trans g.symm)

private structure CutEdge {n} (s : SimpleCycle n) (u v : Fin n) where
  path : List (Fin n)
  nodup : path.Nodup
  absent : ¬FinGraph.PathUsesEdge path u v
  weights : ∀ w : Fin n → Fin n → Nat, (∀ x y, w x y = w y x) →
      around w s.vertices = stepSum w path + w u v

private theorem cutNeighbors {n} (s : SimpleCycle n) {v} (hv : v ∈ s.vertices) :
    ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ Nonempty (CutEdge s v a) ∧ Nonempty (CutEdge s v b) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hv
  have nd : (v :: (r ++ l)).Nodup := by
    have hd := s.distinct
    rw [eq] at hd
    simp_all [List.nodup_append,List.nodup_cons] <;> grind
  have len : 2 ≤ (r ++ l).length := by
    have := s.size
    simp [eq] at *
    omega
  have rot (w : Fin n → Fin n → Nat) :
      around w s.vertices = around w (v :: (r ++ l)) := by rw [eq]; exact rotateSum w l (v :: r)
  generalize hz : r ++ l = z at nd len rot
  cases z with
  | nil => simp at len
  | cons a z =>
    rcases List.eq_nil_or_concat z with rfl | ⟨m,b,ez⟩
    · simp at len
    · rw [List.concat_eq_append] at ez
      subst z
      have ha : a ≠ v ∧ b ≠ v ∧ a ≠ b := by
        simp_all [List.nodup_cons,List.nodup_append] <;> grind
      refine ⟨a,b,ha.1,ha.2.1,ha.2.2,?_,?_⟩
      · refine ⟨⟨a :: (m ++ [b,v]),?_,?_,?_⟩⟩
        · simp_all [List.nodup_cons,List.nodup_append] <;> grind
        · intro use
          have w := (pathUsesEdge_iff_stepSum_pos v a _).mp use
          have cut := stepSum_cut (edgeIndicator v a) (a :: m) b [v]
          have fresh : v ∉ a :: (m ++ [b]) := by simpa [List.nodup_cons] using (List.nodup_cons.mp nd).1
          have zero : ¬FinGraph.PathUsesEdge (a :: (m ++ [b])) v a := fun h => fresh (pathUsesEdge_mem _ h).1
          have := mt (pathUsesEdge_iff_stepSum_pos v a _).mpr zero
          simp only [List.cons_append,stepSum] at cut
          have ev : edgeIndicator v a b v = 0 := by unfold edgeIndicator; grind
          omega
        · intro w hs
          rw [rot]
          simp [around,stepSum,List.append_assoc,Nat.add_comm]
      · refine ⟨⟨v :: a :: (m ++ [b]),nd,?_,?_⟩⟩
        · intro use
          have h : ¬FinGraph.PathUsesEdge (a :: (m ++ [b])) v b :=
            fun e => (List.nodup_cons.mp nd).1 (pathUsesEdge_mem _ e).1
          change ((_ ∧ _) ∨ (_ ∧ _)) ∨ _ at use
          grind
        · intro w hs
          rw [rot]
          have h := stepSum_cut w (v :: a :: m) b [v]
          simp [around,List.append_assoc,stepSum,hs b v] at h ⊢
          omega

private theorem CutEdge.spec {n} {s : SimpleCycle n} {a b} (cut : CutEdge s a b) (u v) :
    (s.edge u v ↔ FinGraph.PathUsesEdge cut.path u v ∨ endPair a b u v) ∧
    ¬(FinGraph.PathUsesEdge cut.path u v ∧ endPair a b u v) := by
  constructor
  · rw [SimpleCycle.edge,cut.weights _ (edgeIndicator_symm u v),pathUsesEdge_iff_stepSum_pos]
    unfold endPair edgeIndicator
    split <;> grind
  · rintro ⟨used,pair⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cut.absent used
    · have eq : edgeIndicator a b = edgeIndicator b a := by
        funext i j
        unfold edgeIndicator
        grind
      have no := cut.absent
      rw [pathUsesEdge_iff_stepSum_pos, eq] at no
      exact no ((pathUsesEdge_iff_stepSum_pos ..).mp used)

/-- Cutting one edge from each of three edge-disjoint Hamilton cycles
    gives three paths. The three removed edges form a fourth simple path. -/
theorem three_hamilton_cycles_four_paths {n} (G : FinGraph n) (A B C : SimpleCycle n)
    (spansA : ∀ u, u ∈ A.vertices) (spansC : ∀ u, u ∈ C.vertices)
    (separate : ∀ u v, ¬(A.edge u v ∧ B.edge u v) ∧ ¬(B.edge u v ∧ C.edge u v) ∧
                        ¬(A.edge u v ∧ C.edge u v))
    (partition : ∀ u v, G.adj u v = true ↔ A.edge u v ∨ B.edge u v ∨ C.edge u v) :
    G.HasPathDecomp 4 := by
  have ne : B.vertices ≠ [] := fun eq => by have := B.size; simp [eq] at this
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil B.vertices ne
  obtain ⟨v,_,vu,_,_,⟨cutB⟩,_⟩ := cutNeighbors B hu
  obtain ⟨a,_,au,_,_,⟨cutA⟩,_⟩ := cutNeighbors A (spansA u)
  obtain ⟨c₁,c₂,h₁,h₂,hc,ca,cb⟩ := cutNeighbors C (spansC v)
  have choose : ∃ c, c ≠ a ∧ c ≠ v ∧ Nonempty (CutEdge C v c) := by
    by_cases eq : c₁ = a
    · exact ⟨c₂,by grind,h₂,cb⟩
    · exact ⟨c₁,eq,h₁,ca⟩
  obtain ⟨c,ca,cv,⟨cutC⟩⟩ := choose
  have eb : B.edge u v := (cutB.spec u v).1.mpr (.inr (.inl ⟨rfl,rfl⟩))
  have av : a ≠ v := by
    rintro rfl
    exact (separate u a).1 ⟨(cutA.spec u a).1.mpr (.inr (.inl ⟨rfl,rfl⟩)),eb⟩
  have cu : c ≠ u := by
    rintro rfl
    exact (separate c v).2.1 ⟨eb,(cutC.spec c v).1.mpr (.inr (.inr ⟨rfl,rfl⟩))⟩
  let rainbow := [a,u,v,c]
  let p (i : Fin 4) := if i = 0 then cutA.path else if i = 1 then cutB.path else
    if i = 2 then cutC.path else rainbow
  have useR (x y) : FinGraph.PathUsesEdge rainbow x y ↔
      endPair u a x y ∨ endPair u v x y ∨ endPair v c x y := by
    simp [rainbow,FinGraph.PathUsesEdge,endPair]; grind
  have classify (x y) := And.intro (cutA.spec x y) (And.intro (cutB.spec x y) (cutC.spec x y))
  refine ⟨4,p,by decide,?_,?_,?_⟩
  · intro i
    refine ⟨?_,(chainAdj_iff_used_edges G _).mpr ?_⟩
    · dsimp [p]
      split <;> first | exact cutA.nodup | split
      all_goals first | exact cutB.nodup | split
      all_goals first | exact cutC.nodup | simp_all [rainbow]; grind
    · intro x y h
      apply (partition x y).mpr
      have := classify x y
      have := useR x y
      unfold p at h
      grind
  · intro x y edge
    have e := (partition x y).mp edge
    have h := classify x y
    have r := useR x y
    by_cases pA : FinGraph.PathUsesEdge cutA.path x y
    · exact ⟨0,pA⟩
    by_cases pB : FinGraph.PathUsesEdge cutB.path x y
    · exact ⟨1,pB⟩
    by_cases pC : FinGraph.PathUsesEdge cutC.path x y
    · exact ⟨2,pC⟩
    exact ⟨3,show FinGraph.PathUsesEdge rainbow x y by grind⟩
  · intro i j x y h₁ h₂
    have := separate x y
    have := classify x y
    have := useR x y
    unfold p at h₁ h₂
    grind

end GallaiPath.Solution
