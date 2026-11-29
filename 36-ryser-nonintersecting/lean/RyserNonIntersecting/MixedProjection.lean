import RyserNonIntersecting.MixedCore

namespace RyserNonIntersecting.MixedCore
open PartiteHypergraph

theorem excludes_seven {H : PartiteHypergraph 4 m} (E : Embedding H) (hm : H.MatchingAtMost 2)
    (f : Fin 7 → Fin m) : ¬H.ProjectedMatching 0 1 f := by
  intro proj
  let Q : List (Fin 4 × Fin 6) := [(1,0),(1,3),(1,4),(1,1),(1,2),(0,3)]
  have mem : Q ∈ queries := by decide
  have choice (i) : ∃ t : Fin 6, H.edge (f i) Q[t.val].1 = E.label Q[t.val].1 Q[t.val].2 := by
    obtain ⟨s,hs,eq⟩ := cover_extension E hm mem (f i)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨j,hj⟩,eq⟩
  let g (i) := (choice i).choose
  have val (i) := (choice i).choose_spec
  have inj (i j) (eq : g i = g j) : i = j := by
    have a := val i
    change H.edge (f i) Q[(g i).val].1 = E.label Q[(g i).val].1 Q[(g i).val].2 at a
    rw [eq] at a
    have same := a.trans (val j).symm
    have coordinate : ∀ t : Fin 6, Q[t.val].1 = 0 ∨ Q[t.val].1 = 1 := by decide
    rcases coordinate (g j) with p|p <;> rw [p] at same
    · exact proj.1 _ _ same
    · exact proj.2 _ _ same
  have nd : ((List.finRange 7).map g).Nodup := (List.nodup_finRange 7).map (f := g)
    (fun ⦃i j⦄ ne eq => ne (inj i j eq))
  have sub : (List.finRange 7).map g ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
  have bound := nd.length_le_of_subset sub
  simp at bound

end RyserNonIntersecting.MixedCore
