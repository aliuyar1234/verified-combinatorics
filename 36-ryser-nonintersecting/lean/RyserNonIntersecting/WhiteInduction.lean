import RyserNonIntersecting.WhiteClasses.Complete
import RyserNonIntersecting.White

namespace RyserNonIntersecting.White
open PartiteHypergraph

/-- A projected matching of size `3*k+1` saves one covering vertex. -/
def ProjectionBound (k : Nat) : Prop :=
  ∀ {m} (H : PartiteHypergraph 4 m), H.MatchingAtMost k →
    ∀ f : Fin (3*k+1) → Fin m, H.ProjectedMatching 0 1 f →
      H.HasTransversalAtMost (3*k-1)

/-- One projection bound implies the ordinary Ryser bound at the next matching number. -/
theorem ryser_succ_of_projection_bound {k : Nat} (hk : 1 ≤ k) (hw : ProjectionBound k) :
    Target_Ryser 4 (k+1) := by
  intro m H hm
  apply Classical.byContradiction
  intro bad
  have no : ¬H.HasTransversalAtMost (3*k+3) := by simpa [Nat.mul_add] using bad
  obtain ⟨f,hf⟩ := projectedMatching_of_noCover no 0 1
  obtain ⟨e,g,hg⟩ := descend (n := 3*k+1) (d := 2*k+2) hm no f hf (by omega) (by omega)
  obtain ⟨S,hs,hits⟩ := lift_residual_cover (hw _ (residual_matching hm e) g hg)
  exact no ⟨S,by omega,hits⟩

/-- In particular White10 alone suffices at matching number four. -/
theorem four_four_of_white10 (hw : ProjectionBound 3) : Target_Ryser 4 4 :=
  ryser_succ_of_projection_bound (k := 3) (by decide) hw

/-- The known case at matching number three suffices to start the all-rank-four reduction. -/
theorem all_four_of_projection_bounds (hw : ∀ k, 3 ≤ k → ProjectionBound k) :
    ∀ ν, Target_Ryser 4 ν := by
  intro ν
  match ν with
  | 0 =>
    intro m H hm
    exact ⟨[],by decide,fun a => False.elim (hm ⟨fun _ => a,fun i j ne => by omega⟩)⟩
  | 1 =>
    intro m H hm
    apply Classical.byContradiction
    intro no
    obtain ⟨f,hf⟩ := projectedMatching_of_noCover no 0 1
    obtain ⟨s,hs,hits⟩ := projectionLemma (intersecting_of_one hm) f hf
    exact no ⟨s,by omega,hits⟩
  | 2 => exact four_two
  | 3 =>
    exact ryser_succ_of_projection_bound (k := 2) (by decide)
      (fun _ hm f hf => WhiteSearch.whiteSeven hm f hf)
  | k+4 => exact ryser_succ_of_projection_bound (k := k+3) (by omega) (hw _ (by omega))

/-- A failure at the next projection bound forces equality in the preceding one. -/
theorem tight_projection_residual {k : Nat} (hk : 1 ≤ k) (hw : ProjectionBound k)
    {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost (k+1))
    (no : ¬ H.HasTransversalAtMost (3*k+2))
    (f : Fin (3*k+4) → Fin m) (hf : H.ProjectedMatching 0 1 f) :
    ∃ e, ∃ g : Fin (3*k+1) → Fin (H.disjointRows e).length,
      (H.residual e).ProjectedMatching 0 1 g ∧ (H.residual e).HasTransversalAtMost (3*k-1) ∧
      ¬ (H.residual e).HasTransversalAtMost (3*k-2) := by
  obtain ⟨e,g,hg⟩ := descend (n := 3*k+1) (d := 2*k+1) hm no f hf (by omega) (by omega)
  refine ⟨e,g,hg,hw _ (residual_matching hm e) g hg,?_⟩
  intro h
  obtain ⟨s,hs,hit⟩ := lift_residual_cover h
  exact no ⟨s,by omega,hit⟩

/-- Rows of the named color, with their original labels. -/
def colorRows (c : Fin m → Bool) (b : Bool) : List (Fin m) :=
  (List.finRange m).filter (fun e => c e == b)

private theorem mem_colorRows (c : Fin m → Bool) (b : Bool) (e : Fin m) :
    e ∈ colorRows c b ↔ c e = b := by simp [colorRows,List.mem_finRange]

private theorem partition_count (xs : List α) (c : α → Bool) :
    (xs.filter (fun i => c i == true)).length +
      (xs.filter (fun i => c i == false)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : c x <;> simp [h] at * <;> omega

private theorem restrict_projection {H : PartiteHypergraph 4 m} (c : Fin m → Bool) (b : Bool)
    (f : Fin n → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (h : d ≤ (colorRows (fun i => c (f i)) b).length) :
    ∃ g : Fin d → Fin (colorRows c b).length, (H.subgraph (colorRows c b)).ProjectedMatching 0 1 g := by
  let L := colorRows (fun i => c (f i)) b
  have len : d ≤ L.length := h
  let pick (i : Fin d) := L[i.val]'(by omega)
  have col (i) : c (f (pick i)) = b := (mem_colorRows (fun t => c (f t)) b (pick i)).mp (List.getElem_mem ..)
  have loc (i) := List.mem_iff_getElem.mp ((mem_colorRows c b _).mpr (col i))
  let g (i : Fin d) : Fin (colorRows c b).length := ⟨(loc i).choose,(loc i).choose_spec.1⟩
  have edge (i p) : (H.subgraph (colorRows c b)).edge (g i) p = H.edge (f (pick i)) p := by
    change H.edge ((colorRows c b)[(loc i).choose]'(loc i).choose_spec.1) p = _
    rw [(loc i).choose_spec.2]
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have inj (i j : Fin d) (eq : pick i = pick j) : i = j := by
    apply Fin.ext
    have ne (x y : Fin d) (lt : x.val < y.val) : pick x ≠ pick y :=
      (List.pairwise_iff_getElem.mp nd) _ _ _ _ lt
    by_cases ij : i.val < j.val
    · exact False.elim (ne i j ij eq)
    by_cases ji : j.val < i.val
    · exact False.elim (ne j i ji eq.symm)
    omega
  refine ⟨g,?_,?_⟩ <;> intro i j eq <;> rw [edge,edge] at eq
  · exact inj _ _ (hf.1 _ _ eq)
  · exact inj _ _ (hf.2 _ _ eq)

private theorem ordinary_of_bound {k} (hw : ProjectionBound k) {H : PartiteHypergraph 4 m}
    (hm : H.MatchingAtMost k) : H.HasTransversalAtMost (3*k) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,hf⟩ := projectedMatching_of_noCover no 0 1
  obtain ⟨s,hs,hit⟩ := hw H hm f hf
  exact no ⟨s,by omega,hit⟩

private theorem glue_covers {H : PartiteHypergraph 4 m} (c : Fin m → Bool)
    (ht : (H.subgraph (colorRows c true)).HasTransversalAtMost t)
    (hf : (H.subgraph (colorRows c false)).HasTransversalAtMost s) :
    H.HasTransversalAtMost (t+s) := by
  obtain ⟨U,hu,hitU⟩ := ht
  obtain ⟨V,hv,hitV⟩ := hf
  refine ⟨U++V,by simp; omega,fun e => ?_⟩
  cases h : c e
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem_colorRows c false e).mpr h)
    obtain ⟨p,hp,he⟩ := hitV ⟨j,hj⟩
    exact ⟨p,List.mem_append_right _ hp,by simpa [subgraph,eq] using he⟩
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem_colorRows c true e).mpr h)
    obtain ⟨p,hp,he⟩ := hitU ⟨j,hj⟩
    exact ⟨p,List.mem_append_left _ hp,by simpa [subgraph,eq] using he⟩

/-- Projection bounds add when the rows split into classes with the stated matching budgets.
The two classes may share vertices. -/
theorem projection_bound_of_partition {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (wa : ProjectionBound a) (wb : ProjectionBound b) {H : PartiteHypergraph 4 m}
    (c : Fin m → Bool) (ma : (H.subgraph (colorRows c true)).MatchingAtMost a)
    (mb : (H.subgraph (colorRows c false)).MatchingAtMost b)
    (f : Fin (3*(a+b)+1) → Fin m) (hf : H.ProjectedMatching 0 1 f) :
    H.HasTransversalAtMost (3*(a+b)-1) := by
  let cf (i) := c (f i)
  have count : (colorRows cf true).length + (colorRows cf false).length = 3*(a+b)+1 := by
    simpa [colorRows] using partition_count (List.finRange _) cf
  by_cases many : 3*a+1 ≤ (colorRows cf true).length
  · obtain ⟨g,hg⟩ := restrict_projection c true f hf many
    obtain ⟨s,hs,hit⟩ := glue_covers c (wa _ ma g hg) (ordinary_of_bound wb mb)
    exact ⟨s,by omega,hit⟩
  · have many' : 3*b+1 ≤ (colorRows cf false).length := by omega
    obtain ⟨g,hg⟩ := restrict_projection c false f hf many'
    obtain ⟨s,hs,hit⟩ := glue_covers c (ordinary_of_bound wa ma) (wb _ mb g hg)
    exact ⟨s,by omega,hit⟩

/-- White10 holds whenever deleting one intersecting class leaves no disjoint triple. -/
theorem white10_of_partition {H : PartiteHypergraph 4 m} (c : Fin m → Bool)
    (one : (H.subgraph (colorRows c true)).MatchingAtMost 1)
    (two : (H.subgraph (colorRows c false)).MatchingAtMost 2)
    (f : Fin 10 → Fin m) (hf : H.ProjectedMatching 0 1 f) : H.HasTransversalAtMost 8 :=
  projection_bound_of_partition (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (fun _ hm => projectionLemma (intersecting_of_one hm))
    (fun _ hm => WhiteSearch.whiteSeven hm) c one two f hf

private def hitsQuery (H : PartiteHypergraph 4 m) (Q : List (Fin 4 × Nat)) (e : Fin m) :=
  Q.any (fun z => H.edge e z.1 == z.2)

private theorem hitsQuery_iff {H : PartiteHypergraph 4 m} {Q : List (Fin 4 × Nat)} {e : Fin m} :
    hitsQuery H Q e = true ↔ ∃ z ∈ Q, H.edge e z.1 = z.2 := by simp [hitsQuery]

/-- If seven projected rows survive a query of at most three vertices, there is a
disjoint triple outside it in any family without an eight-cover. -/
theorem triple_of_surviving_seven {H : PartiteHypergraph 4 m}
    (no : ¬H.HasTransversalAtMost 8) (Q : List (Fin 4 × Nat)) (size : Q.length ≤ 3)
    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (avoids : ∀ i z, z ∈ Q → H.edge (f i) z.1 ≠ z.2) :
    ∃ g : Fin 3 → Fin m, (∀ i j, i ≠ j → ¬H.EdgesIntersect (g i) (g j)) ∧
      ∀ i z, z ∈ Q → H.edge (g i) z.1 ≠ z.2 := by
  let c := hitsQuery H Q
  let rows := colorRows c false
  let G := H.subgraph rows
  have none : ¬G.MatchingAtMost 2 := by
    intro hm
    have length : 7 ≤ (colorRows (fun i => c (f i)) false).length := by
      have miss (i) : c (f i) = false := by
        cases h : c (f i)
        · rfl
        · obtain ⟨z,hz,eq⟩ := hitsQuery_iff.mp h
          exact False.elim (avoids i z hz eq)
      simp [colorRows,miss]
      decide
    obtain ⟨g,hg⟩ := restrict_projection c false f hf length
    have cover : (H.subgraph (colorRows c true)).HasTransversalAtMost 3 := by
      refine ⟨Q,size,fun i => ?_⟩
      exact hitsQuery_iff.mp ((mem_colorRows c true _).mp (List.getElem_mem ..))
    exact no (glue_covers c cover (WhiteSearch.whiteSeven hm g hg))
  obtain ⟨g,hg⟩ := Classical.not_not.mp none
  refine ⟨fun i => rows[(g i).val],hg,?_⟩
  intro i z hz eq
  have off := (mem_colorRows c false _).mp (List.getElem_mem (l := rows) (g i).isLt)
  have on := hitsQuery_iff.mpr ⟨z,hz,eq⟩
  change c _ = true at on
  simp_all

/-- Every query of three vertices from the two projected parts preserves at least
seven rows of a ten-row projection. Such a query forces three disjoint edges. -/
theorem white10_triple_outside_projected_parts {H : PartiteHypergraph 4 m}
    (no : ¬H.HasTransversalAtMost 8) (f : Fin 10 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (Q : List (Fin 4 × Nat)) (size : Q.length ≤ 3)
    (head : ∀ z ∈ Q, z.1 = 0 ∨ z.1 = 1) :
    ∃ g : Fin 3 → Fin m, (∀ i j, i ≠ j → ¬H.EdgesIntersect (g i) (g j)) ∧
      ∀ i z, z ∈ Q → H.edge (g i) z.1 ≠ z.2 := by
  classical
  let c := hitsQuery H Q
  let cf (i) := c (f i)
  let hit := colorRows cf true
  have chosen (i : Fin hit.length) : ∃ z ∈ Q, H.edge (f hit[i.val]) z.1 = z.2 :=
    hitsQuery_iff.mp ((mem_colorRows cf true _).mp (List.getElem_mem ..))
  let z (i : Fin hit.length) := (chosen i).choose
  have spec (i) : z i ∈ Q ∧ H.edge (f hit[i.val]) (z i).1 = (z i).2 := (chosen i).choose_spec
  have nd : hit.Nodup := (List.nodup_finRange _).filter _
  have inj (i j : Fin hit.length) (eq : z i = z j) : i = j := by
    have same : H.edge (f hit[i.val]) (z i).1 = H.edge (f hit[j.val]) (z i).1 :=
      (spec i).2.trans (eq ▸ (spec j).2.symm)
    have heq : hit[i.val] = hit[j.val] := by
      rcases head _ (spec i).1 with h|h <;> rw [h] at same
      · exact hf.1 _ _ same
      · exact hf.2 _ _ same
    apply Fin.ext
    have ne (x y : Fin hit.length) (lt : x.val < y.val) : hit[x.val] ≠ hit[y.val] :=
      (List.pairwise_iff_getElem.mp nd) _ _ _ _ lt
    by_cases ij : i.val < j.val
    · exact False.elim (ne i j ij heq)
    by_cases ji : j.val < i.val
    · exact False.elim (ne j i ji heq.symm)
    omega
  have zm : ((List.finRange hit.length).map z).Nodup :=
    (List.nodup_finRange _).map (f := z) (fun ⦃i j⦄ ne eq => ne (inj i j eq))
  have sub : (List.finRange hit.length).map z ⊆ Q := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact (spec i).1
  have bound : (colorRows cf true).length ≤ Q.length := by simpa [hit] using zm.length_le_of_subset sub
  have count : (colorRows cf true).length + (colorRows cf false).length = 10 := by
    simpa [colorRows] using partition_count (List.finRange 10) cf
  obtain ⟨u,hu⟩ := restrict_projection c false f hf (show 7 ≤ (colorRows cf false).length by omega)
  let rows := colorRows c false
  let g (i : Fin 7) := rows[(u i).val]
  apply triple_of_surviving_seven no Q size g hu
  intro i p hp eq
  have off := (mem_colorRows c false _).mp (List.getElem_mem (l := rows) (u i).isLt)
  have on : c (g i) = true := hitsQuery_iff.mpr ⟨p,hp,eq⟩
  change c (g i) = false at off
  simp_all

/-- Suppose the smaller projection bounds hold at `a` and `b`. If the bound
fails at `a+b`, every `a`-matching admits an `a+1`-matching in its neighborhood:
every edge of the larger matching meets a member of the given matching. -/
theorem augment_in_neighborhood {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (wa : ProjectionBound a) (wb : ProjectionBound b) {H : PartiteHypergraph 4 m}
    (hm : H.MatchingAtMost (a+b)) (no : ¬H.HasTransversalAtMost (3*(a+b)-1))
    (f : Fin (3*(a+b)+1) → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (u : Fin a → Fin m) (hu : ∀ i j, i ≠ j → ¬H.EdgesIntersect (u i) (u j)) :
    ∃ v : Fin (a+1) → Fin m, (∀ i j, i ≠ j → ¬H.EdgesIntersect (v i) (v j)) ∧
      ∀ i, ∃ j, H.EdgesIntersect (v i) (u j) := by
  classical
  let c (e : Fin m) := decide (∃ j, H.EdgesIntersect e (u j))
  let far := colorRows c false
  have residual : (H.subgraph far).MatchingAtMost b := by
    rintro ⟨v,hv⟩
    let w (i : Fin (b+1)) := far[(v i).val]
    have disj (i j) : ¬H.EdgesIntersect (w i) (u j) := by
      intro h
      have off := (mem_colorRows c false _).mp (List.getElem_mem (l := far) (v i).isLt)
      have on : c (w i) = true := decide_eq_true ⟨j,h⟩
      change c (w i) = false at off
      simp_all
    apply hm
    let allRows : Fin (a+(b+1)) → Fin m := Fin.addCases u w
    refine ⟨allRows,?_⟩
    intro i j
    refine Fin.addCases (m := a) (n := b+1) (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (m := a) (n := b+1) (fun y => ?_) (fun y => ?_) j
    · simpa [allRows] using fun (ne : Fin.castAdd (b+1) x ≠ Fin.castAdd (b+1) y) =>
        hu x y (fun eq => ne (congrArg (Fin.castAdd (b+1)) eq))
    · intro _ ⟨p,hp⟩
      exact disj y x ⟨p,by simpa [allRows] using hp.symm⟩
    · intro _ h
      exact disj x y (by simpa [allRows] using h)
    · intro ne
      simpa [allRows,w,subgraph,EdgesIntersect] using hv x y (fun eq => ne (congrArg (Fin.natAdd a) eq))
  have near : ¬(H.subgraph (colorRows c true)).MatchingAtMost a :=
    fun cut => no (projection_bound_of_partition ha hb wa wb c cut residual f hf)
  obtain ⟨v,hv⟩ := Classical.not_not.mp near
  refine ⟨fun i => (colorRows c true)[(v i).val],hv,fun i => ?_⟩
  exact of_decide_eq_true ((mem_colorRows c true _).mp (List.getElem_mem ..))

/-- In a White10 obstruction every edge meets two mutually disjoint edges. -/
theorem white10_pair_meeting_edge {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 8) (f : Fin 10 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (e : Fin m) : ∃ v : Fin 2 → Fin m, (∀ i j, i ≠ j → ¬H.EdgesIntersect (v i) (v j)) ∧
      ∀ i, H.EdgesIntersect (v i) e := by
  obtain ⟨v,hv,meet⟩ := augment_in_neighborhood (a := 1) (b := 2) (by decide) (by decide)
    (fun _ h => projectionLemma (intersecting_of_one h)) (fun _ h => WhiteSearch.whiteSeven h)
    hm no f hf (fun _ => e) (fun i j h => by omega)
  exact ⟨v,hv,fun i => (meet i).choose_spec⟩

/-- Every disjoint pair meets a disjoint triple, with incidence at each member
of the triple. -/
theorem white10_triple_meeting_pair {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 8) (f : Fin 10 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (u : Fin 2 → Fin m) (hu : ∀ i j, i ≠ j → ¬H.EdgesIntersect (u i) (u j)) :
    ∃ v : Fin 3 → Fin m, (∀ i j, i ≠ j → ¬H.EdgesIntersect (v i) (v j)) ∧
      ∀ i, ∃ j, H.EdgesIntersect (v i) (u j) :=
  augment_in_neighborhood (a := 2) (b := 1) (by decide) (by decide)
    (fun _ h => WhiteSearch.whiteSeven h) (fun _ h => projectionLemma (intersecting_of_one h))
    hm no f hf u hu

end RyserNonIntersecting.White
