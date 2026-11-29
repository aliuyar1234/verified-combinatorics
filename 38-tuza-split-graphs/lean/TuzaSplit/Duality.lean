import TuzaSplit.Books

namespace TuzaSplit

private theorem increasing_edge {G : FinGraph n} {t : Triangle n} (ht : G.IsTri t)
    {e : Edge n} (h : e ∈ triEdges t) : e.1.val < e.2.val := by
  simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ht.1
  · exact Nat.lt_trans ht.1 ht.2.1
  · exact ht.2.1

private theorem cannot_hit_both {G : FinGraph n} {t u : Triangle n}
    (ht : G.IsTri t) (hu : G.IsTri u) (dis : TriEdgeDisjoint t u)
    {e : Edge n} (a : HitsTri e t) (b : HitsTri e u) : False := by
  rcases a with a|a <;> rcases b with b|b
  · exact dis _ a b
  · have h₁ := increasing_edge ht a; have h₂ := increasing_edge hu b; dsimp at h₂; omega
  · have h₁ := increasing_edge ht a; have h₂ := increasing_edge hu b; dsimp at h₁; omega
  · exact dis _ a b

theorem packing_le_cover (G : FinGraph n) (p : List (Triangle n))
    (valid : ∀ t ∈ p, G.IsTri t) (dis : p.Pairwise TriEdgeDisjoint)
    (hc : G.HasTriCoverAtMost c) : p.length ≤ c := by
  classical
  obtain ⟨s,len,_,hit⟩ := hc
  let pick (t : Triangle n) := if h : ∃ e ∈ s, HitsTri e t then h.choose else (t.1,t.2.1)
  have spec t (ht : t ∈ p) : pick t ∈ s ∧ HitsTri (pick t) t := by
    have h := hit t (valid t ht)
    dsimp only [pick]
    rw [dite_eq_left h]
    exact h.choose_spec
  have nodup : (p.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have same : pick p[i] = pick p[j] := eq
    exact cannot_hit_both (valid _ (List.getElem_mem hi)) (valid _ (List.getElem_mem hj))
      (List.pairwise_iff_getElem.mp dis i j hi hj lt)
      (same ▸ (spec _ (List.getElem_mem hi)).2) (spec _ (List.getElem_mem hj)).2
  have sub : p.map pick ⊆ s := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact (spec t ht).1
  simpa using Nat.le_trans (nodup.length_le_of_subset sub) len

theorem packing_at_most_of_cover (G : FinGraph n) (hc : G.HasTriCoverAtMost c) :
    G.TriPackingAtMost c := by
  intro ⟨f,valid,dis⟩
  let p := (List.finRange (c+1)).map f
  have hp : p.Pairwise TriEdgeDisjoint := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply dis
    intro eq
    have bad := congrArg Fin.val eq
    simp only [List.getElem_finRange] at bad
    change i = j at bad
    omega
  have bound := packing_le_cover G p (by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact valid i) hp hc
  simp [p] at bound
  omega

end TuzaSplit
