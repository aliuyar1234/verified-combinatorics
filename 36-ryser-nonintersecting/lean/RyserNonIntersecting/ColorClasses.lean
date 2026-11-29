import RyserNonIntersecting.White

namespace RyserNonIntersecting.White
open PartiteHypergraph

private theorem fourOfSeven (c : Fin 7 → Bool) :
    ∃ h : Fin 4 → Fin 7, (∀ i j, h i = h j → i = j) ∧ ∀ i, c (h i) = c (h 0) := by
  let L (b : Bool) := (List.finRange 7).filter (fun i => c i == b)
  have count (xs : List (Fin 7)) : (xs.filter (fun i => c i == true)).length +
      (xs.filter (fun i => c i == false)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hx : c x <;> simp [hx] at * <;> omega
  have n : (L true).length + (L false).length = 7 := count _
  have existsB : ∃ b, 4 ≤ (L b).length := by
    by_cases yes : 4 ≤ (L true).length
    · exact ⟨true,yes⟩
    · exact ⟨false,by omega⟩
  obtain ⟨b,len⟩ := existsB
  let h (i : Fin 4) := (L b)[i.val]'(by omega)
  have chosen (i) : c (h i) = b := by
    have hi : h i ∈ L b := List.getElem_mem ..
    simpa [L] using (List.mem_filter.mp hi).2
  have nd : (L b).Nodup := (List.nodup_finRange _).filter _
  refine ⟨h,?_,fun i => (chosen i).trans (chosen 0).symm⟩
  intro i j eq
  apply Classical.byContradiction
  intro hne
  have apart (x y : Fin 4) (lt : x.val < y.val) : h x ≠ h y :=
    (List.pairwise_iff_getElem.mp nd) _ _ _ _ lt
  by_cases lt : i.val < j.val
  · exact apart i j lt eq
  · exact apart j i (by omega) eq.symm

/-- A tight rank-four residual with seven projected rows cannot be split into
two intersecting edge families, even when their vertex sets may overlap. -/
theorem no_two_classes {H : PartiteHypergraph 4 m} (f : Fin 7 → Fin m)
    (base : H.ProjectedMatching 0 1 f) (no : ¬H.HasTransversalAtMost 5) (color : Fin m → Bool) :
    ¬ (∀ a b, color a = color b → H.EdgesIntersect a b) := by
  intro same
  obtain ⟨h,inj,mono⟩ := fourOfSeven (fun i => color (f i))
  let v := color (f (h 0))
  let L (b : Bool) := (List.finRange m).filter (fun a => color a == b)
  let G (b) := H.subgraph (L b)
  have mem (a b) : a ∈ L b ↔ color a = b := by simp [L,List.mem_finRange]
  have hi (b) : (G b).IsIntersecting := by
    intro a d
    exact same _ _ (((mem _ b).1 (List.getElem_mem ..)).trans ((mem _ b).1 (List.getElem_mem ..)).symm)
  have loc (a b) (e : color a = b) := List.mem_iff_getElem.mp ((mem a b).2 e)
  have pick (i) := loc _ _ (mono i)
  let idx (i : Fin 4) : Fin (L v).length := ⟨(pick i).choose,(pick i).choose_spec.1⟩
  have val (i j) : (G v).edge (idx i) j = H.edge (f (h i)) j := by
    change H.edge ((L v)[(pick i).choose]'(pick i).choose_spec.1) j = _
    rw [(pick i).choose_spec.2]
  have proj : (G v).ProjectedMatching 0 1 idx := by
    constructor <;> intro i j e <;> rw [val,val] at e
    · exact inj _ _ (base.1 _ _ e)
    · exact inj _ _ (base.2 _ _ e)
  obtain ⟨S,hs,hitS⟩ := projectionLemma (hi v) idx proj
  have other : (G (!v)).HasTransversalAtMost 3 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨g,hg⟩ := projectedMatching_of_noCover bad 0 1
    obtain ⟨T,ht,hit⟩ := projectionLemma (hi _) g hg
    exact bad ⟨T,by omega,hit⟩
  obtain ⟨T,ht,hitT⟩ := other
  apply no
  refine ⟨S++T,by simp; omega,fun a => ?_⟩
  by_cases ca : color a = v
  · obtain ⟨j,hj,eq⟩ := loc _ _ ca
    obtain ⟨p,hp,he⟩ := hitS ⟨j,hj⟩
    exact ⟨p,List.mem_append_left _ hp,by simpa [G,subgraph,eq] using he⟩
  · have cv : color a = !v := by cases z : color a <;> cases w : v <;> simp_all
    obtain ⟨j,hj,eq⟩ := loc _ _ cv
    obtain ⟨p,hp,he⟩ := hitT ⟨j,hj⟩
    exact ⟨p,List.mem_append_right _ hp,by simpa [G,subgraph,eq] using he⟩

end RyserNonIntersecting.White
