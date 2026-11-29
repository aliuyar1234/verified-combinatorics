import AharoniBerger.CoverReduction
import AharoniBerger.CoverSolvedMixed

namespace AharoniBerger.Solution

theorem rainbow_simple_mixed_five : SixMixed.SimpleMixed :=
  CoverReduction.mixed_of_catalog CoverOrbitMixed.classified CoverOrbitMixed.solved

theorem ab_simple_n6 : Target_AB_Simple_n6 := simple_n6_of_mixed rainbow_simple_mixed_five

end AharoniBerger.Solution
