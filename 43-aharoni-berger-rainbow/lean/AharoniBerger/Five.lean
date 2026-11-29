import AharoniBerger.FiveParallelClose
import AharoniBerger.PathFinite

namespace AharoniBerger.Solution

/-- Every obstruction with three four-edge rows and a five-edge row has a common
edge in all short rows. Their left supports also coincide. -/
theorem obstruction_4445 : FiveParallel.MixedObstruction :=
  FiveParallel.obstruction_of_left_support FiveObst.left_contains

/-- Increasing another short row to size five always produces a rainbow. -/
theorem rainbow_4455 {L R : Nat} (f : Fin 5 → Fin L × Fin R) (g h : Fin 4 → Fin L × Fin R)
    (q : Fin 5 → Fin L × Fin R) (hf : FourMixed.Matching f) (hg : FourMixed.Matching g)
    (hh : FourMixed.Matching h) (hq : FourMixed.Matching q) : FiveParallel.FourRainbow f g h q :=
  FiveParallel.rainbow_4455 obstruction_4445 f g h q hf hg hh hq

/-- Three simple matchings of size four and a fourth of size five have a rainbow. -/
theorem ab_simple_four_four_four_five : FiveReduction.SimpleMixed :=
  FiveParallel.simple_mixed obstruction_4445

/-- Five matchings of size six have a full rainbow, allowing parallel edges. -/
theorem ab_n5 : Target_AB_n5 :=
  FiveParallel.multigraph_of_square obstruction_4445 LatinSix.simple_board

theorem ab_simple_n5 : Target_AB_Simple_n5 :=
  fun L R F _ => ab_n5 L R F

end AharoniBerger.Solution
