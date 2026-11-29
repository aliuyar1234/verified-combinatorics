import AharoniBerger.CoverMixedResult
import AharoniBerger.CoverSixResult
import AharoniBerger.SixLabels
import AharoniBerger.SixResults
import AharoniBerger.Four
import AharoniBerger.Near
import AharoniBerger.GlobalSharp
import AharoniBerger.GlobalTwo
import AharoniBerger.ShapeCanonical
import AharoniBerger.Slope
import AharoniBerger.Asymptotic
import AharoniBerger.ExactLower
import AharoniBerger.Five
import AharoniBerger.FiveClassify
import AharoniBerger.SixSimple
import AharoniBerger.PathSix
import AharoniBerger.SixSimpleDisjoint

namespace AharoniBerger.Solution

/-- Trivial base case `n = 0`. -/
theorem ab_n0 : AharoniBergerAt 0 1 := by
  intro L R F
  exact ⟨fun c => Fin.elim0 c, fun c₁ _ _ => Fin.elim0 c₁⟩

/-- Trivial base case `n = 1`. -/
theorem ab_n1 : AharoniBergerAt 1 2 := by
  intro L R F
  refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
  intro c₁ c₂ hne
  exact absurd (Fin.ext (by omega)) hne

end AharoniBerger.Solution
