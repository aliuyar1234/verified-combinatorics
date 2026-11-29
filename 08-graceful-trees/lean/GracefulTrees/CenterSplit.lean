import GracefulTrees.Transfer

namespace GracefulTrees.Transfer

/-- Add a new central neighbor to the old root. Move the selected branches
across this central edge; their internal edges keep both endpoints. -/
abbrev centerSplit (P : RootedPattern) (pick : Fin P.size → Bool) : RootedPattern :=
  reattach P.addLeaf P.addLeaf.root (Fin.lastCases false pick)

/-- Whole branches at an old zero root can be placed on either side of the
new central edge in pairs whose old labels sum to q+1. -/
noncomputable def center_split_labeling {P : RootedPattern} (F : RootedLabeling P)
    (pick : Fin P.size → Bool) (atRoot : ∀ j, pick j=true → (P.edge j).1=P.root)
    (paired : ∀ j, pick j=true → ∃ k, pick k=true ∧
      (F.label (P.edge j).2).val+(F.label (P.edge k).2).val=P.size+1) :
    RootedLabeling (centerSplit P pick) := by
  let selected : Fin (P.size+1) → Bool := Fin.lastCases false pick
  have old (v : Fin (P.size+1)) :
      (F.addLeaf.label v.castSucc).val=P.size+1-(F.label v).val := by
    simp [RootedLabeling.addLeaf,Fin.lastCases_castSucc]
  apply labeling F.addLeaf P.root.castSucc P.addLeaf.root selected
  · intro j; induction j using Fin.lastCases with
    | last => simp [selected]
    | cast j =>
      intro hit
      have hj : pick j=true := by simpa [selected] using hit
      simp [RootedPattern.addLeaf,atRoot j hj]
  · intro j; induction j using Fin.lastCases with
    | last => simp [selected]
    | cast j =>
      intro hit; have hj : pick j=true := by simpa [selected] using hit
      obtain ⟨k,sel,bal⟩ := paired j hj
      refine ⟨k.castSucc,by simpa [selected] using sel,?_⟩
      simp only [RootedPattern.addLeaf,Fin.lastCases_castSucc,old,F.zero,Fin.val_zero,Nat.sub_zero]
      have nz : (F.addLeaf.label (Fin.last (P.size+1))).val=0 := congrArg Fin.val F.addLeaf.zero
      rw [nz]; have := (F.label (P.edge j).2).isLt; have := (F.label (P.edge k).2).isLt; omega

theorem graceful_center_split {n} {T : FinTree n} {P : RootedPattern} (F : RootedLabeling P)
    (pick : Fin P.size → Bool) (atRoot : ∀ j, pick j=true → (P.edge j).1=P.root)
    (paired : ∀ j, pick j=true → ∃ k, pick k=true ∧
      (F.label (P.edge j).2).val+(F.label (P.edge k).2).val=P.size+1)
    (tree : RealizesPattern T (centerSplit P pick)) : IsGraceful T :=
  graceful_of_realizesPattern (center_split_labeling F pick atRoot paired) tree

end GracefulTrees.Transfer
