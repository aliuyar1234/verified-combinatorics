import RyserConjecture.Targets

namespace RyserConjecture.PartiteHypergraph

/-- Applying a smaller intersecting Ryser theorem to a projection after deleting
all edges hit by S would complete the cover. Thus two surviving rows must be
disjoint on all selected parts. -/
theorem disjointProjection {s r m t : Nat} (smaller : Target_Ryser_Intersecting s)
    {H : PartiteHypergraph r m} (noCover : ¬ H.HasTransversalAtMost t)
    (S : List (Fin r × Nat)) (budget : S.length + (s-1) ≤ t) (parts : Fin s → Fin r) :
    ∃ a b, (∀ p ∈ S, H.edge a p.1 ≠ p.2) ∧ (∀ p ∈ S, H.edge b p.1 ≠ p.2) ∧
      ∀ j, H.edge a (parts j) ≠ H.edge b (parts j) := by
  classical
  let avoids (a : Fin m) := ∀ p ∈ S, H.edge a p.1 ≠ p.2
  let rows := (List.finRange m).filter (fun a => decide (avoids a))
  have mem (a : Fin m) : a ∈ rows ↔ avoids a := by simp [rows,List.mem_finRange a]
  let G : PartiteHypergraph s rows.length := ⟨fun j i => H.edge rows[j.val] (parts i)⟩
  apply Classical.byContradiction
  intro no
  have intersect : G.IsIntersecting := by
    intro a b
    apply Classical.byContradiction
    intro separate
    apply no
    refine ⟨rows[a.val],rows[b.val],(mem _).1 (List.getElem_mem ..),
      (mem _).1 (List.getElem_mem ..),fun j h => separate ⟨j,h⟩⟩
  obtain ⟨C,hc,cover⟩ := smaller _ G intersect
  let lift (p : Fin s × Nat) := (parts p.1,p.2)
  apply noCover
  refine ⟨S ++ C.map lift,by simp; omega,?_⟩
  intro a
  by_cases ha : avoids a
  · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((mem a).2 ha)
    obtain ⟨p,hp,h⟩ := cover ⟨j,hj⟩
    refine ⟨lift p,List.mem_append_right _ (List.mem_map_of_mem hp),?_⟩
    change H.edge rows[j] (parts p.1) = p.2 at h
    simpa only [he] using h
  · apply Classical.byContradiction
    intro miss
    exact ha (fun p hp h => miss ⟨p,List.mem_append_left _ hp,h⟩)

/-- Every row missing the common coordinates of an almost equal pair uses
one of the two crossed assignments on the remaining parts. -/
theorem crossOrientation {H : PartiteHypergraph r m} (hi : H.IsIntersecting)
    {a b w : Fin m} {p q : Fin r}
    (hp : H.edge a p ≠ H.edge b p) (hq : H.edge a q ≠ H.edge b q)
    (share : ∀ k, k ≠ p → k ≠ q → H.edge a k = H.edge b k)
    (avoid : ∀ k, k ≠ p → k ≠ q → H.edge w k ≠ H.edge a k) :
    (H.edge w p = H.edge a p ∧ H.edge w q = H.edge b q) ∨
    (H.edge w p = H.edge b p ∧ H.edge w q = H.edge a q) := by
  obtain ⟨i,ha⟩ := hi w a
  obtain ⟨j,hb⟩ := hi w b
  have ea : i = p ∨ i = q := by
    by_cases h : i = p
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hq => avoid i h hq ha)
  have eb : j = p ∨ j = q := by
    by_cases h : j = p
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hq => avoid j h hq (hb.trans (share j h hq).symm))
  grind

end RyserConjecture.PartiteHypergraph
