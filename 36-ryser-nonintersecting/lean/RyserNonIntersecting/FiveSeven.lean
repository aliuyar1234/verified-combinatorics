import RyserNonIntersecting.FiveSevenCoreData
import RyserNonIntersecting.FiveSevenStructural
import RyserNonIntersecting.FiveIncidence

namespace RyserNonIntersecting
open PartiteHypergraph

/-- Seven rows disjoint on two distinct parts of an intersecting rank-five family
force a three-vertex transversal of the entire family. -/
theorem five_projected_seven {H : PartiteHypergraph 5 m} {p q : Fin 5} (hi : H.IsIntersecting)
    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching p q f) (ne : p ≠ q) : H.HasTransversalAtMost 3 := by
  have rest : ∀ p q : Fin 5, p ≠ q → ∃ a b c : Fin 5, ∀ t : Fin 5,
      t = p ∨ t = q ∨ t = a ∨ t = b ∨ t = c := by decide +kernel
  obtain ⟨a,b,c,all⟩ := rest p q ne
  let part (i : Fin 5) := [p,q,a,b,c][i.val]
  let G : PartiteHypergraph 5 m := ⟨fun e j => H.edge e (part j)⟩
  have g : G.IsIntersecting := by
    intro e d
    obtain ⟨i,h⟩ := hi e d
    rcases all i with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  obtain ⟨S,hs,cover⟩ := FiveSevenStructural.of_seed FiveSevenData.closeAABBC (H := G) g f hf
  let lift (z : Fin 5 × Nat) := (part z.1,z.2)
  refine ⟨S.map lift,by simpa using hs,fun e => ?_⟩
  obtain ⟨z,hz,eq⟩ := cover e
  exact ⟨lift z,List.mem_map_of_mem hz,eq⟩

/-- A residual of an eight-cover obstruction has at most six projected rows
on any two distinct parts. -/
theorem five_residual_no_seven {H : PartiteHypergraph 5 m} {p q : Fin 5} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (e : Fin m) (f : Fin 7 → Fin (H.disjointRows e).length)
    (ne : p ≠ q) : ¬(H.residual e).ProjectedMatching p q f := by
  intro hf
  exact no (lift_residual_cover (five_projected_seven (intersecting_of_one (residual_matching hm e)) f hf ne))

private def hits (H : PartiteHypergraph 5 m) (e a : Fin m) : Bool :=
  (List.finRange 5).any (fun p => H.edge a p == H.edge e p)

private theorem hit_iff (H : PartiteHypergraph 5 m) (e a : Fin m) :
    hits H e a = true ↔ H.EdgesIntersect a e := by simp [hits,EdgesIntersect,List.mem_finRange]

/-- Every edge meets all but at most six rows of every projected matching. -/
theorem five_projected_hits {H : PartiteHypergraph 5 m} {p q : Fin 5} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (e : Fin m) (f : Fin n → Fin m)
    (hf : H.ProjectedMatching p q f) (ne : p ≠ q) :
    n - 6 ≤ ((List.finRange n).filter (fun i => (List.finRange 5).any
      (fun j => H.edge (f i) j == H.edge e j))).length := by
  let P (i : Fin n) := hits H e (f i)
  let L := (List.finRange n).filter (fun i => !(P i))
  have count (xs : List (Fin n)) : (xs.filter P).length + (xs.filter (fun i => !(P i))).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : P x <;> simp [h] at * <;> omega
  have cap : L.length ≤ 6 := by
    apply Classical.byContradiction
    intro long
    let idx (k : Fin 7) := L[k.val]'(by omega)
    have misses (k : Fin 7) : f (idx k) ∈ H.disjointRows e := by
      apply mem_disjointRows.mpr
      have nohit := (List.mem_filter.mp (show idx k ∈ L from List.getElem_mem ..)).2
      intro h
      have yes : P (idx k) = true := (hit_iff ..).mpr h
      simp [yes] at nohit
    let index (k : Fin 7) := List.mem_iff_getElem.mp (misses k)
    let r (k : Fin 7) : Fin (H.disjointRows e).length := ⟨(index k).choose,(index k).choose_spec.1⟩
    have val (k j) : (H.residual e).edge (r k) j = H.edge (f (idx k)) j := by
      change H.edge _ j = _
      rw [(index k).choose_spec.2]
    have inj (i j : Fin 7) (h : idx i = idx j) : i = j := by
      have nd : L.Nodup := (List.nodup_finRange n).filter _
      have diff (u v : Fin 7) (lt : u.val < v.val) : idx u ≠ idx v := (List.pairwise_iff_getElem.mp nd) _ _ _ _ lt
      by_cases lt : i.val < j.val
      · exact False.elim (diff i j lt h)
      by_cases lt : j.val < i.val
      · exact False.elim (diff j i lt h.symm)
      omega
    apply five_residual_no_seven hm no e r ne
    constructor <;> intro i j eq <;> rw [val,val] at eq
    · exact inj i j (hf.1 _ _ eq)
    · exact inj i j (hf.2 _ _ eq)
  have total : ((List.finRange n).filter P).length + L.length = n := by simpa [L] using count (List.finRange n)
  change n - 6 ≤ ((List.finRange n).filter P).length
  omega

/-- On any chosen pair of parts, at most six vertices of those parts already
cover every edge disjoint from the given edge. -/
theorem five_residual_pair_cover {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (e : Fin m) (p q : Fin 5) (ne : p ≠ q) :
    ∃ S : List (Fin 5 × Nat), S.length ≤ 6 ∧ (∀ v ∈ S, v.1 = p ∨ v.1 = q) ∧
      ∀ a, ¬H.EdgesIntersect a e → ∃ v ∈ S, H.edge a v.1 = v.2 := by
  let part (i : Fin 2) := if i = 0 then p else q
  let G : PartiteHypergraph 2 (H.disjointRows e).length := ⟨fun a j => (H.residual e).edge a (part j)⟩
  have small : G.HasTransversalAtMost 6 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨g,hg⟩ := projectedMatching_of_noCover bad 0 1
    exact five_residual_no_seven hm no e g ne hg
  obtain ⟨S,hs,hit⟩ := small
  let lift (v : Fin 2 × Nat) := (part v.1,v.2)
  refine ⟨S.map lift,by simpa using hs,?_,?_⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    by_cases h : u.1 = 0 <;> simp [lift,part,h]
  · intro a ha
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp (mem_disjointRows.mpr ha)
    obtain ⟨v,hv,he⟩ := hit ⟨k,hk⟩
    exact ⟨lift v,List.mem_map_of_mem hv,by simpa [lift,G,subgraph,eq] using he⟩

/-- Nine rows projected onto parts zero and one cannot share a vertex
in each of parts two and three in an eight-cover obstruction. -/
theorem five_no_two_common_tail {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (f : Fin 9 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (x y : Nat) (cx : ∀ i, H.edge (f i) 2 = x) (cy : ∀ i, H.edge (f i) 3 = y) : False := by
  classical
  obtain ⟨a,b,_,avoid,len⟩ := five_incidence hm no f hf [(2,x),(3,y)] (by simp)
  let free (i : Fin 9) := (List.finRange 5).all fun j =>
    decide (j.val < 2) || ((H.edge (f i) j != H.edge a j) && (H.edge (f i) j != H.edge b j))
  let L := (List.finRange 9).filter free
  have bound : L.length ≤ 4 := len
  let S : List (Fin 5 × Nat) := [(2,x),(3,y),(4,H.edge a 4),(4,H.edge b 4)]
  let code (i : Fin 9) : Fin 5 × Nat := (4,H.edge (f i) 4)
  obtain ⟨e,miss⟩ := avoidingEdge no (S ++ L.map code) (by simp [S]; omega)
  have simple (v) (hv : v ∈ S) := miss v (List.mem_append_left _ hv)
  have ex : H.edge e 2 ≠ x := simple (2,x) (by simp [S])
  have ey : H.edge e 3 ≠ y := simple (3,y) (by simp [S])
  have ea : H.edge e 4 ≠ H.edge a 4 := simple (4,H.edge a 4) (by simp [S])
  have eb : H.edge e 4 ≠ H.edge b 4 := simple (4,H.edge b 4) (by simp [S])
  have last (i) : H.edge e 4 ≠ H.edge (f i) 4 := by
    intro eq
    have hx := avoid (2,x) (by simp)
    have hy := avoid (3,y) (by simp)
    have mem : i ∈ L := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,List.all_eq_true.mpr (fun j _ => ?_)⟩
      have cases5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases cases5 with rfl|rfl|rfl|rfl|rfl
      all_goals simp_all <;> grind
    exact miss (code i) (List.mem_append_right _ (List.mem_map_of_mem mem)) eq
  have single (p : Fin 5) (inj : ∀ i j, H.edge (f i) p = H.edge (f j) p → i = j) :
      ∃ u : Fin 9, ∀ i, H.edge (f i) p = H.edge e p → i = u := by
    by_cases has : ∃ u, H.edge (f u) p = H.edge e p
    · obtain ⟨u,hu⟩ := has
      exact ⟨u,fun i hi => inj i u (hi.trans hu.symm)⟩
    · exact ⟨0,fun _ hi => False.elim (has ⟨_,hi⟩)⟩
  obtain ⟨u,hu⟩ := single 0 hf.1
  obtain ⟨v,hv⟩ := single 1 hf.2
  let seen := (List.finRange 9).filter fun i => hits H e (f i)
  have sub : seen ⊆ [u,v] := by
    intro i hi
    obtain ⟨j,hj⟩ := (hit_iff ..).mp (List.mem_filter.mp hi).2
    have cases5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases5 with rfl|rfl|rfl|rfl|rfl
    · simp [hu i hj]
    · simp [hv i hj]
    · exact False.elim (ex (hj.symm.trans (cx i)))
    · exact False.elim (ey (hj.symm.trans (cy i)))
    · exact False.elim (last i hj.symm)
  have nd : seen.Nodup := (List.nodup_finRange 9).filter _
  have few : seen.length ≤ 2 := nd.length_le_of_subset sub
  have many : 9 - 6 ≤ seen.length := five_projected_hits hm no e f hf (by decide)
  omega

end RyserNonIntersecting
