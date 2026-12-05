import Folkman.Record.Checks.Check2592
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2688ok : ∀ s : OrbitMatrix.Shift, Good 2688 s := by decide +kernel
private theorem row2689ok : ∀ s : OrbitMatrix.Shift, Good 2689 s := by decide +kernel
private theorem row2690ok : ∀ s : OrbitMatrix.Shift, Good 2690 s := by decide +kernel
private theorem row2691ok : ∀ s : OrbitMatrix.Shift, Good 2691 s := by decide +kernel
private theorem row2692ok : ∀ s : OrbitMatrix.Shift, Good 2692 s := by decide +kernel
private theorem row2693ok : ∀ s : OrbitMatrix.Shift, Good 2693 s := by decide +kernel
private theorem row2694ok : ∀ s : OrbitMatrix.Shift, Good 2694 s := by decide +kernel
private theorem row2695ok : ∀ s : OrbitMatrix.Shift, Good 2695 s := by decide +kernel
private theorem row2696ok : ∀ s : OrbitMatrix.Shift, Good 2696 s := by decide +kernel
private theorem row2697ok : ∀ s : OrbitMatrix.Shift, Good 2697 s := by decide +kernel
private theorem row2698ok : ∀ s : OrbitMatrix.Shift, Good 2698 s := by decide +kernel
private theorem row2699ok : ∀ s : OrbitMatrix.Shift, Good 2699 s := by decide +kernel
private theorem row2700ok : ∀ s : OrbitMatrix.Shift, Good 2700 s := by decide +kernel
private theorem row2701ok : ∀ s : OrbitMatrix.Shift, Good 2701 s := by decide +kernel
private theorem row2702ok : ∀ s : OrbitMatrix.Shift, Good 2702 s := by decide +kernel
private theorem row2703ok : ∀ s : OrbitMatrix.Shift, Good 2703 s := by decide +kernel
theorem check2688 : ∀ i, 2688 ≤ i → i < 2704 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2688ok) (singleton row2689ok)) (joinRanges (singleton row2690ok) (singleton row2691ok))) (joinRanges (joinRanges (singleton row2692ok) (singleton row2693ok)) (joinRanges (singleton row2694ok) (singleton row2695ok)))) (joinRanges (joinRanges (joinRanges (singleton row2696ok) (singleton row2697ok)) (joinRanges (singleton row2698ok) (singleton row2699ok))) (joinRanges (joinRanges (singleton row2700ok) (singleton row2701ok)) (joinRanges (singleton row2702ok) (singleton row2703ok)))))
end Folkman.Solution.RoundTwo.Record
