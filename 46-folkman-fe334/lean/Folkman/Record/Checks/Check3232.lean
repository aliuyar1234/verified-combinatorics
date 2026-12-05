import Folkman.Record.Checks.Check3136
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3232ok : ∀ s : OrbitMatrix.Shift, Good 3232 s := by decide +kernel
private theorem row3233ok : ∀ s : OrbitMatrix.Shift, Good 3233 s := by decide +kernel
private theorem row3234ok : ∀ s : OrbitMatrix.Shift, Good 3234 s := by decide +kernel
theorem check3232 : ∀ i, 3232 ≤ i → i < 3235 → ∀ s, Good i s := (joinRanges (singleton row3232ok) (joinRanges (singleton row3233ok) (singleton row3234ok)))
end Folkman.Solution.RoundTwo.Record
