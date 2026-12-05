import Folkman.Record.Checks.Check2576
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2672ok : ∀ s : OrbitMatrix.Shift, Good 2672 s := by decide +kernel
private theorem row2673ok : ∀ s : OrbitMatrix.Shift, Good 2673 s := by decide +kernel
private theorem row2674ok : ∀ s : OrbitMatrix.Shift, Good 2674 s := by decide +kernel
private theorem row2675ok : ∀ s : OrbitMatrix.Shift, Good 2675 s := by decide +kernel
private theorem row2676ok : ∀ s : OrbitMatrix.Shift, Good 2676 s := by decide +kernel
private theorem row2677ok : ∀ s : OrbitMatrix.Shift, Good 2677 s := by decide +kernel
private theorem row2678ok : ∀ s : OrbitMatrix.Shift, Good 2678 s := by decide +kernel
private theorem row2679ok : ∀ s : OrbitMatrix.Shift, Good 2679 s := by decide +kernel
private theorem row2680ok : ∀ s : OrbitMatrix.Shift, Good 2680 s := by decide +kernel
private theorem row2681ok : ∀ s : OrbitMatrix.Shift, Good 2681 s := by decide +kernel
private theorem row2682ok : ∀ s : OrbitMatrix.Shift, Good 2682 s := by decide +kernel
private theorem row2683ok : ∀ s : OrbitMatrix.Shift, Good 2683 s := by decide +kernel
private theorem row2684ok : ∀ s : OrbitMatrix.Shift, Good 2684 s := by decide +kernel
private theorem row2685ok : ∀ s : OrbitMatrix.Shift, Good 2685 s := by decide +kernel
private theorem row2686ok : ∀ s : OrbitMatrix.Shift, Good 2686 s := by decide +kernel
private theorem row2687ok : ∀ s : OrbitMatrix.Shift, Good 2687 s := by decide +kernel
theorem check2672 : ∀ i, 2672 ≤ i → i < 2688 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2672ok) (singleton row2673ok)) (joinRanges (singleton row2674ok) (singleton row2675ok))) (joinRanges (joinRanges (singleton row2676ok) (singleton row2677ok)) (joinRanges (singleton row2678ok) (singleton row2679ok)))) (joinRanges (joinRanges (joinRanges (singleton row2680ok) (singleton row2681ok)) (joinRanges (singleton row2682ok) (singleton row2683ok))) (joinRanges (joinRanges (singleton row2684ok) (singleton row2685ok)) (joinRanges (singleton row2686ok) (singleton row2687ok)))))
end Folkman.Solution.RoundTwo.Record
