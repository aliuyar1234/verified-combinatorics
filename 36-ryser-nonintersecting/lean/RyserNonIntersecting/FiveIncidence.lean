import RyserNonIntersecting.RankFive
import RyserNonIntersecting.Residual

namespace RyserNonIntersecting
open PartiteHypergraph

namespace PartiteHypergraph

theorem meet_of_common_disjoint {H : PartiteHypergraph r m} (hm : H.MatchingAtMost 2)
    {e a b} (ea : ¬H.EdgesIntersect e a) (eb : ¬H.EdgesIntersect e b) :
    H.EdgesIntersect a b := by
  apply Classical.byContradiction
  intro ab
  apply hm
  let f (i : Fin 3) := if i = 0 then e else if i = 1 then a else b
  refine ⟨f,?_⟩
  intro i j ne ⟨p,h⟩
  have cs : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases cs i with rfl|rfl|rfl <;> rcases cs j with rfl|rfl|rfl <;>
    simp_all [f,EdgesIntersect] <;> grind

end PartiteHypergraph

/-- At most four rows of the given projection can meet a disjoint pair only
in the first two parts. The pair can be forced outside any four vertices. -/
theorem five_incidence {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (f : Fin 9 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    (Q : List (Fin 5 × Nat)) (size : Q.length ≤ 4) :
    ∃ a b, ¬H.EdgesIntersect a b ∧
      (∀ z ∈ Q, H.edge a z.1 ≠ z.2 ∧ H.edge b z.1 ≠ z.2) ∧
      ((List.finRange 9).filter (fun i => (List.finRange 5).all fun p =>
        decide (p.val < 2) || ((H.edge (f i) p != H.edge a p) && (H.edge (f i) p != H.edge b p)))).length ≤ 4 := by
  classical
  let avoid (a : Fin m) := ∀ z ∈ Q, H.edge a z.1 ≠ z.2
  let rows := (List.finRange m).filter fun a => decide (avoid a)
  have mem (i) : i ∈ rows ↔ avoid i := by simp [rows,List.mem_finRange]
  have pair : ∃ a b, avoid a ∧ avoid b ∧ ¬H.EdgesIntersect a b := by
    apply Classical.byContradiction
    intro impossible
    let G := H.subgraph rows
    have hi : G.IsIntersecting := by
      intro i j
      exact Classical.byContradiction fun miss => impossible ⟨_,_,
        (mem _).mp (List.getElem_mem (l := rows) i.isLt),
        (mem _).mp (List.getElem_mem (l := rows) j.isLt),miss⟩
    obtain ⟨s,hs,hit⟩ := intersecting_five _ G hi
    apply no
    refine ⟨Q++s,by simp; omega,fun e => ?_⟩
    by_cases he : avoid e
    · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem _).mpr he)
      obtain ⟨p,hp,me⟩ := hit ⟨j,hj⟩
      exact ⟨p,List.mem_append_right _ hp,by simpa [G,subgraph,eq] using me⟩
    · exact Classical.byContradiction fun h => he (fun p hp eq => h ⟨p,List.mem_append_left _ hp,eq⟩)
  obtain ⟨a,b,ha,hb,miss⟩ := pair
  refine ⟨a,b,miss,fun z hz => ⟨ha _ hz,hb _ hz⟩,?_⟩
  let tailFree (i : Fin 9) := (List.finRange 5).all fun p => decide (p.val < 2) ||
    ((H.edge (f i) p != H.edge a p) && (H.edge (f i) p != H.edge b p))
  let L := (List.finRange 9).filter tailFree
  let code (i : Fin 9) : Fin 4 :=
    if H.edge (f i) 0 = H.edge a 0 then 0 else if H.edge (f i) 0 = H.edge b 0 then 1
    else if H.edge (f i) 1 = H.edge a 1 then 2 else 3
  have covers (i) (h : i ∈ L) : H.edge (f i) 0 = H.edge a 0 ∨ H.edge (f i) 0 = H.edge b 0 ∨
      H.edge (f i) 1 = H.edge a 1 ∨ H.edge (f i) 1 = H.edge b 1 := by
    have meets : H.EdgesIntersect (f i) a ∨ H.EdgesIntersect (f i) b := by
      apply Classical.byContradiction; intro ne
      exact miss (meet_of_common_disjoint hm (fun h => ne (.inl h)) (fun h => ne (.inr h)))
    have free p := List.all_eq_true.mp (List.mem_filter.mp h).2 p (List.mem_finRange p)
    rcases meets with ⟨p,hp⟩|⟨p,hp⟩ <;> have hp' := free p <;>
      have parts : p = 0 ∨ p = 1 ∨ 2 ≤ p.val := by omega
    all_goals rcases parts with rfl|rfl|big <;> simp_all <;> omega
  have inj (i) (hi : i ∈ L) (j) (hj : j ∈ L) (eq : code i = code j) : i = j := by
    have ci := covers i hi
    have cj := covers j hj
    have inj0 := hf.1 i j
    have inj1 := hf.2 i j
    unfold code at eq
    grind
  have nd := (List.nodup_finRange 9).filter tailFree
  have mapped : (L.map code).Nodup := List.pairwise_map.mpr (nd.imp_of_mem fun hi hj ne eq => ne (inj _ hi _ hj eq))
  have sub : L.map code ⊆ List.finRange 4 := fun _ _ => List.mem_finRange _
  simpa [L,tailFree] using mapped.length_le_of_subset sub

end RyserNonIntersecting
