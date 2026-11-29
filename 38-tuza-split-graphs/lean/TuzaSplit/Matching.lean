import TuzaSplit.Books

namespace TuzaSplit

/-- Cross triangles in clique-first vertex order. The first condition reserves each base
once. Within one center the pairs must be a matching. -/
def MatchingCompatible (s t : Triangle n) : Prop :=
  (s.1,s.2.1) ≠ (t.1,t.2.1) ∧ (s.2.2 = t.2.2 →
    s.1 ≠ t.1 ∧ s.1 ≠ t.2.1 ∧ s.2.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1)

/-- Combine matchings centered at independent vertices with a packing in the
remaining clique edges. The input triples use clique-first vertex numbering. -/
theorem matching_packing_bound (G : FinGraph n) (cl : Fin n → Bool)
    (cross inside : List (Triangle n))
    (hc : ∀ t ∈ cross, G.IsTri t ∧ cl t.1 = true ∧ cl t.2.1 = true ∧ cl t.2.2 = false)
    (hi : ∀ t ∈ inside, G.IsTri t ∧ cl t.1 = true ∧ cl t.2.1 = true ∧ cl t.2.2 = true)
    (hm : cross.Pairwise MatchingCompatible)
    (hp : inside.Pairwise TriEdgeDisjoint)
    (unused : ∀ s ∈ cross, ∀ t ∈ inside, (s.1,s.2.1) ∉ triEdges t)
    (hv : G.TriPackingAtMost v) : cross.length + inside.length ≤ v := by
  have crossDis : cross.Pairwise TriEdgeDisjoint := by
    apply List.pairwise_iff_getElem.mpr
    intro i j h₁ h₂ lt
    have hm' := List.pairwise_iff_getElem.mp hm i j h₁ h₂ lt
    have hs := hc _ (List.getElem_mem h₁)
    have ht := hc _ (List.getElem_mem h₂)
    intro e es et
    simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at es et
    rcases es with rfl|rfl|rfl <;> rcases et with eq|eq|eq <;>
      simp only [Prod.mk.injEq] at eq <;> grind [MatchingCompatible]
  have both : (cross ++ inside).Pairwise TriEdgeDisjoint := by
    refine List.pairwise_append.mpr ⟨crossDis,hp,?_⟩
    intro s hs t ht e es et
    have col := hc _ hs
    have row := hi _ ht
    simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at es
    rcases es with rfl|rfl|rfl
    · exact unused _ hs _ ht et
    all_goals
      simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at et
      grind
  simpa using packing_length_le G (cross ++ inside)
    (fun t ht => (List.mem_append.mp ht).elim (fun h => (hc _ h).1) (fun h => (hi _ h).1))
    both hv

end TuzaSplit
