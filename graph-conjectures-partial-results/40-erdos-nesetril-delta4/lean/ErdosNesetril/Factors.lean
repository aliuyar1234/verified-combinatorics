import ErdosNesetril.Defs

namespace ErdosNesetril.Solution
open FinGraph

/-- A coloring restricted to a subgraph, with conflicts measured in the ambient graph. -/
def FactorColoring (G F : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin n → Fin k,
    (∀ a b, F.adj a b = true → c a b = c b a) ∧
    ∀ a b x y, F.adj a b = true → F.adj x y = true →
      ¬SameUnorderedEdge a b x y → G.EdgesConflict a b x y → c a b ≠ c x y

/-- Color two edge classes with disjoint palettes. -/
theorem factor_palette_sum {G F H : FinGraph n}
    (cover : ∀ a b, G.adj a b = true → F.adj a b = true ∨ H.adj a b = true)
    (left : FactorColoring G F k) (right : FactorColoring G H l) :
    G.HasStrongEdgeColoring (k+l) := by
  obtain ⟨f,fs,fp⟩ := left
  obtain ⟨g,gs,gp⟩ := right
  let paint := fun a b => if F.adj a b then (f a b).castAdd l else (g a b).natAdd k
  refine ⟨paint, ?_, ?_⟩
  · intro a b hab
    by_cases h : F.adj a b = true
    · simp [paint, h, ← F.symm a b, fs a b h]
    · have hh := (cover a b hab).resolve_left h
      simp [paint, h, ← F.symm a b, gs a b hh]
  · intro a b x y hab hxy hd hc eq
    have val := congrArg Fin.val eq
    dsimp [paint] at val
    split at val <;> rename_i h
    all_goals split at val <;> rename_i h'
    · exact fp _ _ _ _ h h' hd hc (Fin.ext val)
    · simp only [Fin.val_castAdd, Fin.val_natAdd] at val
      have := (f a b).isLt
      omega
    · simp only [Fin.val_castAdd, Fin.val_natAdd] at val
      have := (f x y).isLt
      omega
    · apply gp _ _ _ _ ((cover _ _ hab).resolve_left h) ((cover _ _ hxy).resolve_left h') hd hc
      apply Fin.ext
      simpa using val

private def blockNext (a b : Fin 12) := (a.val/2+1)%6 == b.val/2

/-- The six-cycle with each vertex replaced by two independent vertices. -/
def blowupC6 : FinGraph 12 where
  adj a b := blockNext a b || blockNext b a
  loopless := by decide
  symm := by decide

/-- Select alternating complete bipartite blocks around the six-cycle. -/
def alternatingFactor (odd : Bool) : FinGraph 12 where
  adj a b := (blockNext a b && ((a.val/2%2 == 1) == odd)) ||
    (blockNext b a && ((b.val/2%2 == 1) == odd))
  loopless := by cases odd <;> decide
  symm := by cases odd <;> decide

theorem blowupC6_regular : ∀ v, blowupC6.degree v = 4 := by decide

theorem blowupC6_bipartite : blowupC6.IsBipartite :=
  ⟨fun v => v.val/2%2 == 0, by decide⟩

theorem alternatingFactor_partition : ∀ a b,
    (blowupC6.adj a b = ((alternatingFactor false).adj a b || (alternatingFactor true).adj a b)) ∧
    ¬((alternatingFactor false).adj a b = true ∧ (alternatingFactor true).adj a b = true) := by
  decide

theorem alternatingFactor_regular : ∀ p v, (alternatingFactor p).degree v = 2 := by decide

private def blockEdge (p : Bool) (i : Fin 12) : Fin 12 × Fin 12 :=
  let s := 2*(i.val/4) + p.toNat
  (⟨2*s+i.val%4/2, by cases p <;> simp [s] <;> omega⟩,
   ⟨2*((s+1)%6)+i.val%2, by omega⟩)

/-- Each alternating factor is a twelve-edge clique in the ambient conflict graph. -/
theorem alternatingFactor_lower (p : Bool) (h : FactorColoring blowupC6 (alternatingFactor p) k) :
    12 ≤ k := by
  obtain ⟨c,_,proper⟩ := h
  let f := fun i => c (blockEdge p i).1 (blockEdge p i).2
  have present : ∀ i, (alternatingFactor p).adj (blockEdge p i).1 (blockEdge p i).2 = true := by
    cases p <;> decide
  have dist : ∀ i j, i ≠ j → ¬SameUnorderedEdge (blockEdge p i).1 (blockEdge p i).2
      (blockEdge p j).1 (blockEdge p j).2 := by unfold SameUnorderedEdge; cases p <;> decide
  have conflict : ∀ i j, blowupC6.EdgesConflict (blockEdge p i).1 (blockEdge p i).2
      (blockEdge p j).1 (blockEdge p j).2 := by unfold EdgesConflict; cases p <;> decide
  have diff (i j) (hij : i ≠ j) : f i ≠ f j :=
    proper _ _ _ _ (present i) (present j) (dist i j hij) (conflict i j)
  have nd : ((List.finRange 12).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h => diff _ _ h))
  have sub : (List.finRange 12).map f ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using nd.length_le_of_subset sub

private def blockColor (a b : Fin 12) : Fin 12 :=
  let label := fun (x y : Fin 12) =>
    (⟨4*(x.val/2%3)+2*(x.val%2)+y.val%2, by omega⟩ : Fin 12)
  if blockNext a b then label a b else label b a

theorem blowupC6_upper : blowupC6.HasStrongEdgeColoring 12 := by
  refine ⟨blockColor, by decide, ?_⟩
  intro a b x y ab xy hd hc eq
  have tab : ∀ a b x y : Fin 12, (blowupC6.adj a b && blowupC6.adj x y &&
      (blockColor a b == blockColor x y) && decide (
      (a = x ∨ a = y ∨ b = x ∨ b = y) ∨ blowupC6.adj a x = true ∨
      blowupC6.adj a y = true ∨ blowupC6.adj b x = true ∨ blowupC6.adj b y = true)) = true →
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by decide
  exact hd (tab a b x y (by simpa [ab,xy,eq,EdgesConflict] using hc))

theorem blowupC6_lower (hc : blowupC6.HasStrongEdgeColoring k) : 12 ≤ k := by
  obtain ⟨c,hs,hp⟩ := hc
  have sub : ∀ a b, (alternatingFactor false).adj a b = true → blowupC6.adj a b = true := by decide
  exact alternatingFactor_lower false ⟨c, fun a b h => hs a b (sub _ _ h),
    fun a b x y h j => hp a b x y (sub _ _ h) (sub _ _ j)⟩

end ErdosNesetril.Solution
