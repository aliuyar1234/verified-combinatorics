import ErdosNesetril.SquareGraph

namespace ErdosNesetril.Solution
open FinGraph

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def available (i : Fin 108) (c : Fin 20) : Bool :=
  c.val >= 12 && (i.val < 4 || (if i.val < 8 then c.val <= 16 else c.val >= 15))

private theorem forbidden (i : Fin 108) (c : Fin 20) (blank : i.val < 12)
    (bad : available i c = false) : ∃ j : Fin 108, 12 ≤ j.val ∧
      (squareBoundaryColor j).val = c.val ∧ squareEdgeConflict i j := by
  revert bad blank c i
  unfold squareEdgeConflict EdgesConflict
  decide

-- Four cycle edges and the two pairs of spokes at adjacent roots form an eight-clique.
private def cliqueIndex (opposite : Bool) (s : Fin 8) : Fin 108 :=
  ⟨s.val + (if opposite && s.val >= 4 then 4 else 0),by split <;> omega⟩

/-- Keep every exterior edge fixed and leave just the four cycle edges and eight spokes blank. -/
theorem squareBoundary_no_extension_20 : ¬ ∃ c : Fin 108 → Fin 20,
    (∀ i, 12 ≤ i.val → (c i).val = (squareBoundaryColor i).val) ∧
    (∀ i j, i ≠ j → squareEdgeConflict i j → c i ≠ c j) := by
  rintro ⟨c,fixed,proper⟩
  have avail (i : Fin 108) (hi : i.val < 12) : available i (c i) = true := by
    cases eq : available i (c i) with
    | true => rfl
    | false =>
      obtain ⟨j,hj,hc,conf⟩ := forbidden i (c i) hi eq
      have ne : i ≠ j := by intro e; subst j; omega
      exact False.elim (proper i j ne conf (Fin.ext ((fixed j hj).trans hc).symm))
  have distinct (p : Bool) (i j : Fin 8) (ne : i ≠ j) :
      c (cliqueIndex p i) ≠ c (cliqueIndex p j) := by
    have tab : ∀ p (i j : Fin 8), i ≠ j → cliqueIndex p i ≠ cliqueIndex p j ∧
        squareEdgeConflict (cliqueIndex p i) (cliqueIndex p j) := by unfold squareEdgeConflict EdgesConflict; decide
    exact proper _ _ (tab p i j ne).1 (tab p i j ne).2
  let pool := (List.finRange 20).filter (fun t : Fin 20 => 12 ≤ t.val)
  have len : pool.length = 8 := by decide +revert
  have used (p : Bool) (t : Fin 20) (ht : 12 ≤ t.val) : ∃ i, c (cliqueIndex p i) = t := by
    apply Classical.byContradiction
    intro h
    let l := (List.finRange 8).map (fun i => c (cliqueIndex p i))
    have nd : l.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun ne => distinct p _ _ ne))
    have mem : t ∈ pool := by simpa [pool,List.mem_finRange] using ht
    have sub : l ⊆ pool.erase t := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      have hit := avail (cliqueIndex p i) ((show ∀ p i, (cliqueIndex p i).val < 12 by decide) p i)
      apply (List.mem_erase_of_ne (fun same => h ⟨i,same⟩)).mpr
      simpa [pool,List.mem_finRange] using (Bool.and_eq_true_iff.mp hit).1
    have sz := nd.length_le_of_subset sub
    simp only [l,List.length_map,List.length_finRange,List.length_erase_of_mem mem,len] at sz
    omega
  have narrow (i : Fin 8) (hi : 4 ≤ i.val) : 15 ≤ (c (cliqueIndex false i)).val ∧
      (c (cliqueIndex false i)).val ≤ 16 := by
    let v := cliqueIndex false i
    have vl : 4 ≤ v.val ∧ v.val < 8 := by simpa [v,cliqueIndex] using And.intro hi i.isLt
    have a := avail v (by omega)
    have bounds : 12 ≤ (c v).val ∧ (c v).val ≤ 16 := by
      simpa [available,(show ¬v.val < 4 by omega),vl.2] using a
    obtain ⟨j,eq⟩ := used true (c v) bounds.1
    have jhi : 4 ≤ j.val := by
      apply Classical.byContradiction
      intro small
      have id : cliqueIndex true j = cliqueIndex false j := by simp [cliqueIndex,show ¬4 ≤ j.val by omega]
      exact distinct false j i (by intro e; subst j; omega) (id ▸ eq)
    have w : 8 ≤ (cliqueIndex true j).val ∧ (cliqueIndex true j).val < 12 := by
      simp [cliqueIndex,jhi] <;> omega
    have b := avail (cliqueIndex true j) (by omega)
    have bound : 15 ≤ (c (cliqueIndex true j)).val := by
      simp [available,(show ¬(cliqueIndex true j).val < 4 by omega),
        (show ¬(cliqueIndex true j).val < 8 by omega)] at b
      exact b.2
    exact ⟨eq ▸ bound,bounds.2⟩
  have a := narrow 4 (by decide)
  have b := narrow 5 (by decide)
  have d := narrow 6 (by decide)
  have ab := distinct false 4 5 (by decide)
  have ad := distinct false 4 6 (by decide)
  have bd := distinct false 5 6 (by decide)
  omega

private theorem indexed_proper {c : Fin 108 → Fin 108 → Fin k}
    (proper : ∀ u v x y, squareBranches.adj u v = true → squareBranches.adj x y = true →
      ¬SameUnorderedEdge u v x y → squareBranches.EdgesConflict u v x y → c u v ≠ c x y) :
    ∀ i j, i ≠ j → squareEdgeConflict i j → c i (squareNeighbor i) ≠ c j (squareNeighbor j) := by
  intro i j ne hc
  have edge (i) : squareBranches.adj i (squareNeighbor i) = true := by simp [squareBranches]
  apply proper _ _ _ _ (edge i) (edge j) _ hc
  have anti : ∀ i, squareNeighbor (squareNeighbor i) ≠ i := by decide
  unfold SameUnorderedEdge
  grind

theorem squareBoundary_no_graph_extension_20 : ¬ ∃ c : Fin 108 → Fin 108 → Fin 20,
    (∀ i, 12 ≤ i.val → (c i (squareNeighbor i)).val = (squareBoundaryColor i).val) ∧
    (∀ u v x y, squareBranches.adj u v = true → squareBranches.adj x y = true →
      ¬SameUnorderedEdge u v x y → squareBranches.EdgesConflict u v x y → c u v ≠ c x y) := by
  rintro ⟨c,fix,proper⟩
  exact squareBoundary_no_extension_20 ⟨fun i => c i (squareNeighbor i),fix,indexed_proper proper⟩

theorem squareBranches_lower (h : squareBranches.HasStrongEdgeColoring k) : 8 ≤ k := by
  obtain ⟨c,_,hp⟩ := h
  let f := fun j => c (cliqueIndex false j) (squareNeighbor (cliqueIndex false j))
  have diff {i j : Fin 8} (ne : i ≠ j) : f i ≠ f j := by
    have hit : ∀ i j, i ≠ j → cliqueIndex false i ≠ cliqueIndex false j ∧
        squareEdgeConflict (cliqueIndex false i) (cliqueIndex false j) := by
      unfold squareEdgeConflict EdgesConflict; decide
    exact indexed_proper hp _ _ (hit i j ne).1 (hit i j ne).2
  have nd : ((List.finRange 8).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne => diff ne))
  have sub : (List.finRange 8).map f ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using nd.length_le_of_subset sub

end ErdosNesetril.Solution
