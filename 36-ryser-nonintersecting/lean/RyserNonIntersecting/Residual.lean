import RyserNonIntersecting.Projection

namespace RyserNonIntersecting.PartiteHypergraph

def subgraph (H : PartiteHypergraph r m) (L : List (Fin m)) : PartiteHypergraph r L.length :=
  ⟨fun a => H.edge L[a.val]⟩

noncomputable def disjointRows (H : PartiteHypergraph r m) (e : Fin m) : List (Fin m) := by
  classical exact (List.finRange m).filter (fun a => decide (¬H.EdgesIntersect a e))

@[simp] theorem mem_disjointRows {H : PartiteHypergraph r m} {a e : Fin m} :
    a ∈ H.disjointRows e ↔ ¬H.EdgesIntersect a e := by
  classical simp [disjointRows,List.mem_finRange]

noncomputable abbrev residual (H : PartiteHypergraph r m) (e : Fin m) := H.subgraph (H.disjointRows e)

theorem residual_matching {H : PartiteHypergraph r m} (hm : H.MatchingAtMost (k+1)) (e : Fin m) :
    (H.residual e).MatchingAtMost k := by
  intro ⟨f,hf⟩
  let row (i : Fin (k+1)) := (H.disjointRows e)[(f i).val]
  have miss (i) : ¬ H.EdgesIntersect (row i) e := mem_disjointRows.mp (List.getElem_mem ..)
  apply hm
  refine ⟨Fin.cases e row, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  · simp
  · intro _ ⟨p,h⟩
    exact miss y ⟨p,h.symm⟩
  · intro _ h
    exact miss x h
  · intro ne h
    exact hf x y (fun eq => ne (congrArg Fin.succ eq)) h

theorem intersecting_of_one {H : PartiteHypergraph r m} (hm : H.MatchingAtMost 1) :
    H.IsIntersecting := by
  intro a b
  apply Classical.byContradiction
  intro h
  apply hm
  refine ⟨fun i => if i = 0 then a else b, ?_⟩
  intro i j ne
  have hi : i = 0 ∨ i = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) _
  have hj : j = 0 ∨ j = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) _
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [EdgesIntersect,eq_comm]

theorem lift_residual_cover {H : PartiteHypergraph r m} {e : Fin m}
    (h : (H.residual e).HasTransversalAtMost t) : H.HasTransversalAtMost (r+t) := by
  obtain ⟨S,hs,hit⟩ := h
  refine ⟨(List.finRange r).map (fun i => (i,H.edge e i)) ++ S, by simpa, ?_⟩
  intro a
  by_cases meets : H.EdgesIntersect a e
  · obtain ⟨i,hi⟩ := meets
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)), hi⟩
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (mem_disjointRows.mpr meets)
    obtain ⟨p,hp,he⟩ := hit ⟨j,hj⟩
    exact ⟨p,List.mem_append_right _ hp,by simpa [residual,subgraph,eq] using he⟩

theorem cover_step (cal : ∀ n (G : PartiteHypergraph r n), G.MatchingAtMost k →
    G.HasTransversalAtMost t) {H : PartiteHypergraph r m} (hm : H.MatchingAtMost (k+1)) :
    H.HasTransversalAtMost (r+t) := by
  cases m with
  | zero => exact ⟨[], Nat.zero_le _,fun i => Fin.elim0 i⟩
  | succ n => exact lift_residual_cover (cal _ _ (residual_matching hm 0))

theorem residual_private {H : PartiteHypergraph r m} {e : Fin m}
    (S : List (Fin r × Nat)) (covers : ∀ a, ¬ H.EdgesIntersect a e → ∃ p ∈ S, H.edge a p.1 = p.2)
    (no : ¬ H.HasTransversalAtMost (r-1+S.length)) (i : Fin r) :
    ∃ a, (∀ j, H.edge a j = H.edge e j ↔ j = i) ∧ ∀ p ∈ S, H.edge a p.1 ≠ p.2 := by
  let Q := ((List.finRange r).erase i).map (fun j => (j,H.edge e j))
  obtain ⟨a,miss⟩ := avoidingEdge no (Q ++ S)
    (by simp [Q,List.length_erase_of_mem (List.mem_finRange i)])
  have hs (p) (hp : p ∈ S) := miss p (List.mem_append_right _ hp)
  have meets : H.EdgesIntersect a e := Classical.byContradiction fun ne => by
    obtain ⟨p,hp,h⟩ := covers a ne
    exact hs p hp h
  have only (j) (eq : H.edge a j = H.edge e j) : j = i := by
    apply Classical.byContradiction
    intro ne
    exact miss _ (List.mem_append_left _ (List.mem_map_of_mem
      ((List.mem_erase_of_ne ne).2 (List.mem_finRange j)))) eq
  obtain ⟨j,hj⟩ := meets
  obtain rfl := only j hj
  exact ⟨a,fun p => ⟨only p, fun eq => eq ▸ hj⟩,hs⟩

theorem residual_cover_avoids_edge {H : PartiteHypergraph r m} {e : Fin m}
    (S : List (Fin r × Nat)) (covers : ∀ a, ¬ H.EdgesIntersect a e → ∃ p ∈ S, H.edge a p.1 = p.2)
    (no : ¬ H.HasTransversalAtMost (r-1+S.length)) :
    ∀ p ∈ S, H.edge e p.1 ≠ p.2 := by
  intro p hp eq
  obtain ⟨a,atPart,miss⟩ := residual_private S covers no p.1
  exact miss p hp (((atPart p.1).2 rfl).trans eq)

end RyserNonIntersecting.PartiteHypergraph
