import RyserNonIntersecting.WhiteClasses.Complete

namespace RyserNonIntersecting.White
open PartiteHypergraph

private theorem flat_bound {α β} (L : List α) (sets : α → List β) (weight : α → Nat)
    (bound : ∀ a, (sets a).length ≤ 3 * weight a) :
    (L.flatMap sets).length ≤ 3 * (L.map weight).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := bound a
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

private theorem flat_strict {α β} (L : List α) (sets : α → List β) (weight : α → Nat)
    (bound : ∀ a, (sets a).length ≤ 3 * weight a)
    (someLt : ∃ a ∈ L, (sets a).length < 3 * weight a) :
    (L.flatMap sets).length < 3 * (L.map weight).sum := by
  induction L with
  | nil => simp at someLt
  | cons a L ih =>
    obtain ⟨b,mem,small⟩ := someLt
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have := flat_bound L sets weight bound
      omega
    · have := ih ⟨b,mem,small⟩
      have := bound a
      omega

/-- White's projected bound for a union of classes of matching capacity one or
two. The class capacities sum to k. The classes may share edges or vertices. -/
theorem projection_of_classes {H : PartiteHypergraph 4 m}
    (classes : Fin b → List (Fin m)) (weight : Fin b → Nat)
    (total : ((List.finRange b).map weight).sum = k)
    (covered : ∀ a, ∃ i, a ∈ classes i)
    (limits : ∀ i, (weight i = 1 ∧ (H.subgraph (classes i)).IsIntersecting) ∨
      (weight i = 2 ∧ (H.subgraph (classes i)).MatchingAtMost 2))
    (f : Fin (3*k+1) → Fin m) (proj : H.ProjectedMatching 0 1 f) :
    H.HasTransversalAtMost (3*k-1) := by
  classical
  let G (i) := H.subgraph (classes i)
  let F (i) := (List.finRange (3*k+1)).filter (fun j => decide (f j ∈ classes i))
  have mem (i j) : j ∈ F i ↔ f j ∈ classes i := by simp [F,List.mem_finRange]
  have rich : ∃ i, 3 * weight i < (F i).length := by
    apply Classical.byContradiction
    intro bad
    have bound (i) : (F i).length ≤ 3 * weight i :=
      Nat.le_of_not_lt (fun h => bad ⟨i,h⟩)
    have sub : List.finRange (3*k+1) ⊆ (List.finRange b).flatMap F := by
      intro j _
      obtain ⟨i,hi⟩ := covered (f j)
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,(mem i j).2 hi⟩
    have h := (List.nodup_finRange _).length_le_of_subset sub
    have le := flat_bound (List.finRange b) F weight bound
    rw [total] at le
    simp only [List.length_finRange] at h
    omega
  obtain ⟨c,hc⟩ := rich
  have project (i : Fin b) (n : Nat) (hn : n ≤ (F i).length) :
      ∃ g : Fin n → Fin (classes i).length, (G i).ProjectedMatching 0 1 g := by
    let pick (j : Fin n) := (F i)[j.val]'(by omega)
    have nd := (List.nodup_finRange (3*k+1)).filter (fun j => decide (f j ∈ classes i))
    have inj (u v : Fin n) (eq : pick u = pick v) : u = v := by
      have apart (x y : Fin n) (lt : x.val < y.val) : pick x ≠ pick y :=
        (List.pairwise_iff_getElem.mp nd) _ _ _ _ lt
      by_cases lt : u.val < v.val
      · exact False.elim (apart u v lt eq)
      by_cases gt : v.val < u.val
      · exact False.elim (apart v u gt eq.symm)
      exact Fin.ext (by omega)
    have loc (j) := List.mem_iff_getElem.mp ((mem i (pick j)).1 (List.getElem_mem ..))
    let g (j : Fin n) : Fin (classes i).length := ⟨(loc j).choose,(loc j).choose_spec.1⟩
    have val (j p) : (G i).edge (g j) p = H.edge (f (pick j)) p := by
      change H.edge ((classes i)[(loc j).choose]'_) p = _
      rw [(loc j).choose_spec.2]
    exact ⟨g,fun u v eq => inj u v (proj.1 _ _ (by simpa only [val] using eq)),
      fun u v eq => inj u v (proj.2 _ _ (by simpa only [val] using eq))⟩
  let budget (i) := if i = c then 3*weight i-1 else 3*weight i
  have existsCover (i) : (G i).HasTransversalAtMost (budget i) := by
    rcases limits i with ⟨w,hi⟩ | ⟨w,hm⟩
    · by_cases eq : i = c
      · subst i
        obtain ⟨g,hg⟩ := project c 4 (by omega)
        simpa [budget,w] using projectionLemma hi g hg
      · simp [budget,eq,w]
        apply Classical.byContradiction
        intro no
        obtain ⟨g,hg⟩ := projectedMatching_of_noCover no 0 1
        obtain ⟨S,len,hit⟩ := projectionLemma hi g hg
        exact no ⟨S,by omega,hit⟩
    · by_cases eq : i = c
      · subst i
        obtain ⟨g,hg⟩ := project c 7 (by omega)
        simpa [budget,w] using WhiteSearch.whiteSeven hm g hg
      · simpa [budget,eq,w] using four_two _ _ hm
  let Q (i) := (existsCover i).choose
  have spec (i) := (existsCover i).choose_spec
  have bounds (i) : (Q i).length ≤ 3*weight i := by
    have size := (spec i).1
    change (Q i).length ≤ budget i at size
    unfold budget at size
    split at size <;> omega
  have pos : 0 < weight c := by rcases limits c with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have lt : (Q c).length < 3*weight c := by
    have size := (spec c).1
    change (Q c).length ≤ budget c at size
    simp [budget] at size
    omega
  refine ⟨(List.finRange b).flatMap Q, ?_, fun a => ?_⟩
  · have h := flat_strict (List.finRange b) Q weight bounds ⟨c,List.mem_finRange _,lt⟩
    omega
  · obtain ⟨i,hi⟩ := covered a
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨p,hp,hit⟩ := (spec i).2 ⟨j,hj⟩
    exact ⟨p,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hp⟩,
      by simpa [G,subgraph,eq] using hit⟩

end RyserNonIntersecting.White
