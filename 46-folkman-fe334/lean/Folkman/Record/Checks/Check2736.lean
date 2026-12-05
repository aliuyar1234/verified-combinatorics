import Folkman.Record.Checks.Check2640
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2736ok : ∀ s : OrbitMatrix.Shift, Good 2736 s := by decide +kernel
private theorem row2737ok : ∀ s : OrbitMatrix.Shift, Good 2737 s := by decide +kernel
private theorem row2738ok : ∀ s : OrbitMatrix.Shift, Good 2738 s := by decide +kernel
private theorem row2739ok : ∀ s : OrbitMatrix.Shift, Good 2739 s := by decide +kernel
private theorem row2740ok : ∀ s : OrbitMatrix.Shift, Good 2740 s := by decide +kernel
private theorem row2741ok : ∀ s : OrbitMatrix.Shift, Good 2741 s := by decide +kernel
private theorem row2742ok : ∀ s : OrbitMatrix.Shift, Good 2742 s := by decide +kernel
private theorem row2743ok : ∀ s : OrbitMatrix.Shift, Good 2743 s := by decide +kernel
private theorem row2744ok : ∀ s : OrbitMatrix.Shift, Good 2744 s := by decide +kernel
private theorem row2745ok : ∀ s : OrbitMatrix.Shift, Good 2745 s := by decide +kernel
private theorem row2746ok : ∀ s : OrbitMatrix.Shift, Good 2746 s := by decide +kernel
private theorem row2747ok : ∀ s : OrbitMatrix.Shift, Good 2747 s := by decide +kernel
private theorem row2748ok : ∀ s : OrbitMatrix.Shift, Good 2748 s := by decide +kernel
private theorem row2749ok : ∀ s : OrbitMatrix.Shift, Good 2749 s := by decide +kernel
private theorem row2750ok : ∀ s : OrbitMatrix.Shift, Good 2750 s := by decide +kernel
private theorem row2751ok : ∀ s : OrbitMatrix.Shift, Good 2751 s := by decide +kernel
theorem check2736 : ∀ i, 2736 ≤ i → i < 2752 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2736ok) (singleton row2737ok)) (joinRanges (singleton row2738ok) (singleton row2739ok))) (joinRanges (joinRanges (singleton row2740ok) (singleton row2741ok)) (joinRanges (singleton row2742ok) (singleton row2743ok)))) (joinRanges (joinRanges (joinRanges (singleton row2744ok) (singleton row2745ok)) (joinRanges (singleton row2746ok) (singleton row2747ok))) (joinRanges (joinRanges (singleton row2748ok) (singleton row2749ok)) (joinRanges (singleton row2750ok) (singleton row2751ok)))))
end Folkman.Solution.RoundTwo.Record
