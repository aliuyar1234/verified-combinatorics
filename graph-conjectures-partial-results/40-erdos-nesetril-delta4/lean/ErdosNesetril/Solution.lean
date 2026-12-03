import ErdosNesetril.PairingCertificates
import ErdosNesetril.SquareBoundary
import ErdosNesetril.Components
import ErdosNesetril.Covers
import ErdosNesetril.DegreeThree
import ErdosNesetril.Greedy
import ErdosNesetril.Regularization
import ErdosNesetril.Defs
import ErdosNesetril.Targets

namespace ErdosNesetril.Solution

/-- Starter extremal witness: the balanced 2-vertex blowup of `C₅` (`C₅ ⊠ E₂`, 10 vertices,
    20 edges), which is 4-regular and has `L(G)^2 = K₂₀`, achieving `χ'_s = 20`. -/
def blowupC5 : FinGraph 10 where
  adj u v :=
    let bu := u.val / 2
    let bv := v.val / 2
    let d := (bu + 5 - bv) % 5
    d == 1 || d == 4
  loopless := by decide
  symm := by decide

theorem blowupC5_maxDeg4 : blowupC5.MaxDegAtMost 4 := by
  unfold FinGraph.MaxDegAtMost
  decide

/-- Every pair of distinct edges in `blowupC5` conflicts (`L(blowupC5)^2 = K₂₀`). -/
theorem blowupC5_all_edges_conflict :
    ∀ u v x y : Fin 10,
      blowupC5.adj u v = true → blowupC5.adj x y = true →
      blowupC5.EdgesConflict u v x y := by
  intro u v x y huv hxy
  have h1 : (u.val / 2 + 5 - v.val / 2) % 5 = 1 ∨ (u.val / 2 + 5 - v.val / 2) % 5 = 4 := by
    simpa [blowupC5] using huv
  have h2 : (x.val / 2 + 5 - y.val / 2) % 5 = 1 ∨ (x.val / 2 + 5 - y.val / 2) % 5 = 4 := by
    simpa [blowupC5] using hxy
  have hbu : u.val / 2 < 5 := by omega
  have hbv : v.val / 2 < 5 := by omega
  have hbx : x.val / 2 < 5 := by omega
  have hby : y.val / 2 < 5 := by omega
  -- In C₅, any two edges have endpoints either in adjacent blocks or sharing a block.
  by_cases hux : (u.val / 2 + 5 - x.val / 2) % 5 = 1 ∨ (u.val / 2 + 5 - x.val / 2) % 5 = 4
  · exact Or.inr (Or.inl (by simp [blowupC5, hux]))
  · by_cases huy : (u.val / 2 + 5 - y.val / 2) % 5 = 1 ∨ (u.val / 2 + 5 - y.val / 2) % 5 = 4
    · exact Or.inr (Or.inr (Or.inl (by simp [blowupC5, huy])))
    · by_cases hvx : (v.val / 2 + 5 - x.val / 2) % 5 = 1 ∨ (v.val / 2 + 5 - x.val / 2) % 5 = 4
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [blowupC5, hvx]))))
      · right; right; right; right
        have hvy : (v.val / 2 + 5 - y.val / 2) % 5 = 1 ∨ (v.val / 2 + 5 - y.val / 2) % 5 = 4 := by
          omega
        simp [blowupC5, hvy]

private theorem clique_lower {G : FinGraph n} (edges : Fin t → Fin n × Fin n)
    (present : ∀ i, G.adj (edges i).1 (edges i).2 = true)
    (distinct : ∀ i j, i ≠ j →
      ¬ FinGraph.SameUnorderedEdge (edges i).1 (edges i).2 (edges j).1 (edges j).2)
    (clique : ∀ i j, G.EdgesConflict (edges i).1 (edges i).2 (edges j).1 (edges j).2)
    (hc : G.HasStrongEdgeColoring k) : t ≤ k := by
  obtain ⟨c,_,hp⟩ := hc
  let f := fun i => c (edges i).1 (edges i).2
  have different (i j : Fin t) (h : i ≠ j) : f i ≠ f j :=
    hp _ _ _ _ (present i) (present j) (distinct i j h) (clique i j)
  have hn : ((List.finRange t).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange t).imp (fun h => different _ _ h))
  have sub : (List.finRange t).map f ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using hn.length_le_of_subset sub

private def cycleEdge (i : Fin 20) : Fin 10 × Fin 10 :=
  (⟨2*(i.val/4) + i.val%4/2, by omega⟩,
   ⟨2*((i.val/4+1)%5) + i.val%2, by omega⟩)

theorem blowupC5_lower (hc : blowupC5.HasStrongEdgeColoring k) : 20 ≤ k := by
  apply clique_lower cycleEdge (by decide) ?_ ?_ hc
  · unfold FinGraph.SameUnorderedEdge
    decide
  · intro i j
    apply blowupC5_all_edges_conflict
    all_goals exact (show ∀ t, blowupC5.adj (cycleEdge t).1 (cycleEdge t).2 = true by decide) _

private def cycleColor (u v : Fin 10) : Fin 20 :=
  let encode := fun (a b : Fin 10) =>
    (⟨4*(a.val/2) + 2*(a.val%2) + b.val%2, by omega⟩ : Fin 20)
  if (u.val/2+1)%5 = v.val/2 then encode u v else encode v u

theorem blowupC5_upper : blowupC5.HasStrongEdgeColoring 20 := by
  refine ⟨cycleColor,by decide,?_⟩
  intro a b x y ha hb hd _
  exact (show ∀ a b x y, blowupC5.adj a b = true → blowupC5.adj x y = true →
      ¬ FinGraph.SameUnorderedEdge a b x y → cycleColor a b ≠ cycleColor x y by
    unfold FinGraph.SameUnorderedEdge
    decide) a b x y ha hb hd

theorem blowupC5_triangleFree : blowupC5.TriangleFree := by
  unfold FinGraph.TriangleFree
  decide

/-- The two sides are 0–3 and 4–7. -/
def completeFourFour : FinGraph 8 where
  adj u v := (u.val < 4) != (v.val < 4)
  loopless := by decide
  symm := by decide

theorem completeFourFour_bipartite : completeFourFour.IsBipartite := by
  exact ⟨fun u => decide (u.val < 4), by decide⟩

theorem completeFourFour_degree : ∀ v, completeFourFour.degree v = 4 := by decide

private def bipEdge (i : Fin 16) : Fin 8 × Fin 8 :=
  (⟨i.val/4,by omega⟩,⟨4+i.val%4,by omega⟩)

theorem completeFourFour_lower (hc : completeFourFour.HasStrongEdgeColoring k) : 16 ≤ k := by
  apply clique_lower bipEdge (by decide) ?_ ?_ hc
  · unfold FinGraph.SameUnorderedEdge
    decide
  · unfold FinGraph.EdgesConflict
    decide

private def bipColor (a b : Fin 8) : Fin 16 :=
  ⟨if a.val < 4 then 4*(a.val%4)+b.val%4 else 4*(b.val%4)+a.val%4, by split <;> omega⟩

theorem completeFourFour_upper : completeFourFour.HasStrongEdgeColoring 16 := by
  refine ⟨bipColor,by decide,?_⟩
  intro a b x y ha hb hd _
  exact (show ∀ a b x y, completeFourFour.adj a b = true → completeFourFour.adj x y = true →
      ¬ FinGraph.SameUnorderedEdge a b x y → bipColor a b ≠ bipColor x y by
    unfold FinGraph.SameUnorderedEdge
    decide) a b x y ha hb hd

theorem strongColoring_mono {G : FinGraph n} {k t : Nat} (le : k ≤ t)
    (h : G.HasStrongEdgeColoring k) : G.HasStrongEdgeColoring t := by
  obtain ⟨c,hs,hp⟩ := h
  refine ⟨fun u v => (c u v).castLE le,fun u v h => congrArg (Fin.castLE le) (hs u v h),?_⟩
  intro a b x y hab hxy hd hc eq
  exact hp _ _ _ _ hab hxy hd hc (Fin.ext (congrArg (fun z : Fin t => z.val) eq))

/-- The deficient-root example itself easily fits in the 20-color palette. -/
theorem ternaryTree_colorable : ternaryTree.HasStrongEdgeColoring 20 := by
  let r := fun (v : Fin 40) => 39-v.val
  have width : ∀ v, (afterCut ternaryTree r (r v)).degree v ≤ 1 := by decide +revert
  exact strongColoring_mono (k := 13) (by decide)
    (strongColoring_of_deletion_order ternaryTree_degree.1 r width)

/-- Structural necessities for a counterexample, with no finite-search assumption. -/
theorem delta4_counterexample_structure (bad : Target_Disprove_ErdosNesetril_Delta4) :
    ∃ (m : Nat) (H : FinGraph m), (∀ x y, SameComponent H x y) ∧
      (∀ v, H.degree v = 4) ∧ ¬ H.HasStrongEdgeColoring 20 ∧
      ∃ a x y, x ≠ y ∧ H.adj a x = true ∧ H.adj a y = true ∧
        ¬HasCommonNeighbor H a x ∧ ¬HasCommonNeighbor H a y := by
  classical
  apply Classical.byContradiction
  intro no
  apply bad
  intro n G cap
  apply Classical.byContradiction
  intro fail
  obtain ⟨m,H,conn,reg,hard,_⟩ := connected_regular_counterexample cap (by decide : 0 < 20) fail
  apply hard
  apply strongColoring_mono (k := 19) (by decide)
  apply triangle_matching_19 (fun v => Nat.le_of_eq (reg v))
  intro a x y ax ay nx ny
  exact Classical.byContradiction fun hne => no ⟨m,H,conn,reg,hard,a,x,y,hne,ax,ay,nx,ny⟩

/-- A second sharp bipartite example, obtained by doubling each vertex of the eight-cycle. -/
def blowupC8 : FinGraph 16 where
  adj u v := decide ((u.val/2+1)%8 = v.val/2 ∨ (v.val/2+1)%8 = u.val/2)
  loopless := by decide
  symm := by decide

theorem blowupC8_regular : ∀ v, blowupC8.degree v = 4 := by decide

theorem blowupC8_bipartite : blowupC8.IsBipartite := by
  exact ⟨fun v => v.val/2%2 == 0, by decide⟩

private def eightEdge (i : Fin 32) : Fin 16 × Fin 16 :=
  (⟨2*(i.val/4) + i.val%4/2, by omega⟩,
   ⟨2*((i.val/4+1)%8) + i.val%2, by omega⟩)

private def eightConflict (i j : Fin 32) := blowupC8.EdgesConflict
  (eightEdge i).1 (eightEdge i).2 (eightEdge j).1 (eightEdge j).2

/-- Among every three different edges there is a conflicting pair. -/
theorem blowupC8_lower (hc : blowupC8.HasStrongEdgeColoring k) : 16 ≤ k := by
  obtain ⟨c,_,hp⟩ := hc
  let f := fun i => c (eightEdge i).1 (eightEdge i).2
  have pair (i j : Fin 32) (h : i < j) (conf : eightConflict i j) : f i ≠ f j := by
    have present : ∀ i, blowupC8.adj (eightEdge i).1 (eightEdge i).2 = true := by decide
    have dist : ∀ i j : Fin 32, i < j → ¬FinGraph.SameUnorderedEdge
        (eightEdge i).1 (eightEdge i).2 (eightEdge j).1 (eightEdge j).2 := by
      unfold FinGraph.SameUnorderedEdge
      decide
    exact hp _ _ _ _ (present i) (present j) (dist i j h) conf
  let block := fun (i : Fin 32) => (⟨i.val/4,by omega⟩ : Fin 8)
  let near := fun (a b : Fin 8) => ((a.val+8-b.val)%8 ≤ 2 || (a.val+8-b.val)%8 ≥ 6)
  have three : ∀ i j l : Fin 8, near i j || near j l || near i l := by decide +revert
  have hit : ∀ i j : Fin 32, near (block i) (block j) = true → eightConflict i j := by
    unfold eightConflict FinGraph.EdgesConflict
    decide +revert
  have triple (i j l : Fin 32) (_ : i < j) (_ : j < l) :
      eightConflict i j ∨ eightConflict j l ∨ eightConflict i l := by
    have h := three (block i) (block j) (block l)
    simp only [Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact Or.inl (hit _ _ h)
    · exact Or.inr (Or.inl (hit _ _ h))
    · exact Or.inr (Or.inr (hit _ _ h))
  classical
  let earlier := fun i => ∃ j, j < i ∧ f j = f i
  let slot := fun i => (⟨2*(f i).val + (if earlier i then 1 else 0),by
    split <;> have := (f i).isLt <;> omega⟩ : Fin (2*k))
  have inj_lt (i j : Fin 32) (ij : i < j) : slot i ≠ slot j := by
    intro eq
    have vals := congrArg Fin.val eq
    change 2*(f i).val + (if earlier i then 1 else 0) =
      2*(f j).val + (if earlier j then 1 else 0) at vals
    have same : f i = f j := by apply Fin.ext; split at vals <;> split at vals <;> omega
    have ej : earlier j := ⟨i,ij,same⟩
    have ei : earlier i := by
      by_cases h : earlier i
      · exact h
      · simp [ej,h,same] at vals
    obtain ⟨l,li,hl⟩ := ei
    rcases triple l i j li ij with s | s | s
    · exact pair l i li s hl
    · exact pair i j ij s same
    · exact pair l j (by omega) s (hl.trans same)
  have different (i j : Fin 32) (h : i ≠ j) : slot i ≠ slot j := by
    by_cases lt : i < j
    · exact inj_lt i j lt
    · exact Ne.symm (inj_lt j i (by omega))
  have nd : ((List.finRange 32).map slot).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h => different _ _ h))
  have sub : (List.finRange 32).map slot ⊆ List.finRange (2*k) := fun x _ => List.mem_finRange x
  have num := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_finRange] at num
  omega

private def eightLabel (v : Fin 16) : Fin 8 :=
  ⟨4*(v.val/2%2) + 2*(v.val/4%2) + v.val%2, by omega⟩

theorem blowupC8_upper : blowupC8.HasStrongEdgeColoring 16 :=
  color_pullback eightLabel (by decide) (by decide) completeFourFour_upper

/-- Three consecutive intact blocks give a twelve-edge clique in the switched graph. -/
theorem switchedC6_lower (h : switchedC6.HasStrongEdgeColoring k) : 12 ≤ k := by
  let f : Fin 12 → Fin 36 × Fin 36 := fun i =>
    (⟨6 + 2*(i.val/4) + i.val%4/2, by omega⟩,
     ⟨2*((4+i.val/4)%6) + i.val%2, by omega⟩)
  apply clique_lower f _ _ _ h
  · dsimp [f]; decide
  · dsimp [f]; unfold FinGraph.SameUnorderedEdge; decide
  · dsimp [f]; unfold FinGraph.EdgesConflict; decide

/-- It suffices to close the connected, triangle-free, four-regular case of HSY. -/
theorem hsy_iff_triangleFree_regular : Target_HSY2018_Delta4 ↔
    ∀ n (G : FinGraph n), (∀ x y, SameComponent G x y) → (∀ v, G.degree v = 4) →
      G.TriangleFree → G.HasStrongEdgeColoring 21 := by
  constructor
  · exact fun h n G _ reg _ => h n G (fun v => Nat.le_of_eq (reg v))
  · intro solve n G cap
    apply Classical.byContradiction
    intro fail
    obtain ⟨m,H,conn,reg,hard,_⟩ := connected_regular_counterexample cap (by decide : 0 < 21) fail
    apply hard
    apply solve m H conn reg
    intro a b c ab bc
    cases ac : H.adj a c with
    | false => rfl
    | true => exact False.elim (hard (delta4_connected_triangle_21
        (fun v => Nat.le_of_eq (reg v)) conn ab ac bc))

end ErdosNesetril.Solution
