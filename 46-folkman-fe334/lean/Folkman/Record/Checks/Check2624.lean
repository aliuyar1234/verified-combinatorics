import Folkman.Record.Checks.Check2528
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2624ok : ∀ s : OrbitMatrix.Shift, Good 2624 s := by decide +kernel
private theorem row2625ok : ∀ s : OrbitMatrix.Shift, Good 2625 s := by decide +kernel
private theorem row2626ok : ∀ s : OrbitMatrix.Shift, Good 2626 s := by decide +kernel
private theorem row2627ok : ∀ s : OrbitMatrix.Shift, Good 2627 s := by decide +kernel
private theorem row2628ok : ∀ s : OrbitMatrix.Shift, Good 2628 s := by decide +kernel
private theorem row2629ok : ∀ s : OrbitMatrix.Shift, Good 2629 s := by decide +kernel
private theorem row2630ok : ∀ s : OrbitMatrix.Shift, Good 2630 s := by decide +kernel
private theorem row2631ok : ∀ s : OrbitMatrix.Shift, Good 2631 s := by decide +kernel
private theorem row2632ok : ∀ s : OrbitMatrix.Shift, Good 2632 s := by decide +kernel
private theorem row2633ok : ∀ s : OrbitMatrix.Shift, Good 2633 s := by decide +kernel
private theorem row2634ok : ∀ s : OrbitMatrix.Shift, Good 2634 s := by decide +kernel
private theorem row2635ok : ∀ s : OrbitMatrix.Shift, Good 2635 s := by decide +kernel
private theorem row2636ok : ∀ s : OrbitMatrix.Shift, Good 2636 s := by decide +kernel
private theorem row2637ok : ∀ s : OrbitMatrix.Shift, Good 2637 s := by decide +kernel
private theorem row2638ok : ∀ s : OrbitMatrix.Shift, Good 2638 s := by decide +kernel
private theorem row2639ok : ∀ s : OrbitMatrix.Shift, Good 2639 s := by decide +kernel
theorem check2624 : ∀ i, 2624 ≤ i → i < 2640 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2624ok) (singleton row2625ok)) (joinRanges (singleton row2626ok) (singleton row2627ok))) (joinRanges (joinRanges (singleton row2628ok) (singleton row2629ok)) (joinRanges (singleton row2630ok) (singleton row2631ok)))) (joinRanges (joinRanges (joinRanges (singleton row2632ok) (singleton row2633ok)) (joinRanges (singleton row2634ok) (singleton row2635ok))) (joinRanges (joinRanges (singleton row2636ok) (singleton row2637ok)) (joinRanges (singleton row2638ok) (singleton row2639ok)))))
end Folkman.Solution.RoundTwo.Record
