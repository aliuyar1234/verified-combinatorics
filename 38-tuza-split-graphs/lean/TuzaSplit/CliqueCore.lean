import TuzaSplit.LowDegree

namespace TuzaSplit

def leftHalf (k : Nat) := (List.finRange k).filter (fun i => i.val < k/2)
def rightHalf (k : Nat) := (List.finRange k).filter (fun i => k/2 ≤ i.val)
def halfCost (k : Nat) := chooseTwo (leftHalf k).length + chooseTwo (rightHalf k).length

/-- Finite packing certificate sufficient to absorb degree-two vertices around a clique. -/
def CoreDesign (k : Nat) : Prop :=
  ∃ p : List (Triangle k),
    (∀ t ∈ p, t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
    p.Pairwise TriEdgeDisjoint ∧ 2 * halfCost k ≤ 3*p.length + 2

private def liftTri (f : Fin k → Fin n) (t : Triangle k) : Triangle n :=
  (f t.1,f t.2.1,f t.2.2)

private theorem lift_disjoint (f : Fin k → Fin n) (inj : ∀ a b, f a = f b → a = b)
    {t u : Triangle k} (h : TriEdgeDisjoint t u) : TriEdgeDisjoint (liftTri f t) (liftTri f u) := by
  let g (e : Edge k) := (f e.1, f e.2)
  have eqn (t : Triangle k) : triEdges (liftTri f t) = (triEdges t).map g := rfl
  intro e he he'
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((eqn t) ▸ he)
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((eqn u) ▸ he')
  have : w = z := Prod.ext (inj _ _ (congrArg Prod.fst eq)) (inj _ _ (congrArg Prod.snd eq))
  exact h z hz (this ▸ hw)

/-- The split graph is given by its increasing clique enumeration. The
complement may contain any number of vertices of degree at most two. -/
theorem tuza_of_clique_design (design : CoreDesign k) (G : FinGraph n)
    (f : Fin k → Fin n) (inc : ∀ i j, i < j → f i < f j)
    (clique : ∀ i j, i < j → G.adj (f i) (f j) = true)
    (low : ∀ x, (∀ i, f i ≠ x) → AtMostTwoNeighbors G x)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  obtain ⟨p,sorted,dis,cost⟩ := design
  have inj i j (h : f i = f j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with h'|h'|h'
    · have := inc i j h'; omega
    · exact Fin.ext h'
    · have := inc j i h'; omega
  have valid t (ht : t ∈ p) : G.IsTri (liftTri f t) :=
    let ⟨ab,bc⟩ := sorted t ht
    ⟨inc _ _ ab,inc _ _ bc,clique _ _ ab,clique _ _ bc,clique _ _ (Nat.lt_trans ab bc)⟩
  have pack := packing_length_le G (p.map (liftTri f))
    (fun t ht => by obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; exact valid u hu)
    (List.pairwise_map.mpr (dis.imp (lift_disjoint f inj))) hv
  simp only [List.length_map] at pack
  let A := (leftHalf k).map f
  let B := (rightHalf k).map f
  obtain ⟨core,len,adj,same⟩ := internal_edges G A B
  change core.length ≤ chooseTwo ((leftHalf k).map f).length +
    chooseTwo ((rightHalf k).map f).length at len
  simp only [List.length_map] at len
  change core.length ≤ halfCost k at len
  apply cover_of_book_extension G v hv core adj (by omega)
  have side (x) : x ∈ A ∨ x ∈ B ∨ AtMostTwoNeighbors G x := by
    by_cases h : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := h
      by_cases hi : i.val < k/2
      · exact .inl (List.mem_map.mpr ⟨i, by simp [leftHalf, hi], rfl⟩)
      · exact .inr (.inl (List.mem_map.mpr ⟨i, by simp [rightHalf, Nat.le_of_not_gt hi], rfl⟩))
    · exact .inr (.inr (low x (fun i hi => h ⟨i,hi⟩)))
  intro ⟨a,b,c⟩ ht
  have ⟨_,_,ab,bc,ac⟩ := ht
  rcases side a with ha|ha|ha <;> rcases side b with hb|hb|hb <;>
    rcases side c with hc|hc|hc
  all_goals first
    | exact .inr (book_of_low_degree G _ ht (.inl ha))
    | exact .inr (book_of_low_degree G _ ht (.inr (.inl hb)))
    | exact .inr (book_of_low_degree G _ ht (.inr (.inr hc)))
    | apply Or.inl; apply hits_of_three
      first
        | exact .inl (same ab (by first | exact .inl ⟨ha,hb⟩ | exact .inr ⟨ha,hb⟩))
        | exact .inr (.inl (same ac (by first | exact .inl ⟨ha,hc⟩ | exact .inr ⟨ha,hc⟩)))
        | exact .inr (.inr (same bc (by first | exact .inl ⟨hb,hc⟩ | exact .inr ⟨hb,hc⟩)))

end TuzaSplit
