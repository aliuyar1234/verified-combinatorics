import Folkman.Record.Checks.Check2544
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2640ok : ∀ s : OrbitMatrix.Shift, Good 2640 s := by decide +kernel
private theorem row2641ok : ∀ s : OrbitMatrix.Shift, Good 2641 s := by decide +kernel
private theorem row2642ok : ∀ s : OrbitMatrix.Shift, Good 2642 s := by decide +kernel
private theorem row2643ok : ∀ s : OrbitMatrix.Shift, Good 2643 s := by decide +kernel
private theorem row2644ok : ∀ s : OrbitMatrix.Shift, Good 2644 s := by decide +kernel
private theorem row2645ok : ∀ s : OrbitMatrix.Shift, Good 2645 s := by decide +kernel
private theorem row2646ok : ∀ s : OrbitMatrix.Shift, Good 2646 s := by decide +kernel
private theorem row2647ok : ∀ s : OrbitMatrix.Shift, Good 2647 s := by decide +kernel
private theorem row2648ok : ∀ s : OrbitMatrix.Shift, Good 2648 s := by decide +kernel
private theorem row2649ok : ∀ s : OrbitMatrix.Shift, Good 2649 s := by decide +kernel
private theorem row2650ok : ∀ s : OrbitMatrix.Shift, Good 2650 s := by decide +kernel
private theorem row2651ok : ∀ s : OrbitMatrix.Shift, Good 2651 s := by decide +kernel
private theorem row2652ok : ∀ s : OrbitMatrix.Shift, Good 2652 s := by decide +kernel
private theorem row2653ok : ∀ s : OrbitMatrix.Shift, Good 2653 s := by decide +kernel
private theorem row2654ok : ∀ s : OrbitMatrix.Shift, Good 2654 s := by decide +kernel
private theorem row2655ok : ∀ s : OrbitMatrix.Shift, Good 2655 s := by decide +kernel
theorem check2640 : ∀ i, 2640 ≤ i → i < 2656 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2640ok) (singleton row2641ok)) (joinRanges (singleton row2642ok) (singleton row2643ok))) (joinRanges (joinRanges (singleton row2644ok) (singleton row2645ok)) (joinRanges (singleton row2646ok) (singleton row2647ok)))) (joinRanges (joinRanges (joinRanges (singleton row2648ok) (singleton row2649ok)) (joinRanges (singleton row2650ok) (singleton row2651ok))) (joinRanges (joinRanges (singleton row2652ok) (singleton row2653ok)) (joinRanges (singleton row2654ok) (singleton row2655ok)))))
end Folkman.Solution.RoundTwo.Record
