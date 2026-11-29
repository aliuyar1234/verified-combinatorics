import AharoniBerger.FiveParallel
import AharoniBerger.FiveObst
import AharoniBerger.ReplayShared

namespace AharoniBerger.FiveParallel

/-- Containment of the short rows' left supports suffices because the incidence
calculation on their common support produces a triple-parallel edge. -/
theorem obstruction_of_left_support
    (contains : ∀ {L R : Nat} (f g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R),
      FourMixed.Matching f → FourMixed.Matching g → FourMixed.Matching h → FourMixed.Matching q →
      ¬ FourRainbow f g h q → ∀ i, ∃ j, (f i).1 = (g j).1) : MixedObstruction := by
  intro L R f g h q hf hg hh hq fail
  have ab := contains f g h q hf hg hh hq fail
  have ac := contains f h g q hf hh hg hq (by
    rintro ⟨i,k,j,t,ac,ab,ad,cb,cd,bd⟩
    exact fail ⟨i,j,k,t,ab,ac,ad,⟨cb.1.symm,cb.2.symm⟩,bd,cd⟩)
  exact ⟨FiveRealize.shared_of_common_left hf hg hh hq fail ab ac,ab⟩

theorem simple_mixed (ob : MixedObstruction) : FiveReduction.SimpleMixed := by
  apply FourMixed.mixed_of_normalized
  intro L R f g h q hf hg hh hq fg _ _ _ _ _ _ _ _
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,_,e,_⟩ := (ob L R f g h q hf hg hh hq no).1
  exact fg i j e

/-- The simple six-by-six board is the only remaining case once the mixed
four-colour obstruction is known. -/
theorem multigraph_of_square (ob : MixedObstruction)
    (square : ∀ G : MatchingFamily 5 6 6 6, G.IsSimple → G.HasRainbowMatching) : Target_AB_n5 := by
  intro L R F
  by_cases hs : F.IsSimple
  · exact FiveReduction.reduce (simple_mixed ob) square _ _ F hs
  · exact nonsimple ob F hs

end AharoniBerger.FiveParallel
