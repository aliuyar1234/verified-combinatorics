import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem savedSeeds : edgeReps.all seedTest = true := by decide +kernel
end Folkman.Solution.RoundTwo.Record
