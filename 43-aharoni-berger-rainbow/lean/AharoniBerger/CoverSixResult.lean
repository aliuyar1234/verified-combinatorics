import AharoniBerger.CoverReduction
import AharoniBerger.CoverSolvedSix

namespace AharoniBerger.Solution

theorem ab_n6 : Target_AB_n6 := n6_iff_offboard.mpr
  (CoverReduction.offboard_of_catalog CoverOrbitSix.classified CoverOrbitSix.solved)

end AharoniBerger.Solution
