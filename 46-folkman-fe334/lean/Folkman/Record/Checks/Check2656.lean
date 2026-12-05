import Folkman.Record.Checks.Check2560
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2656ok : ∀ s : OrbitMatrix.Shift, Good 2656 s := by decide +kernel
private theorem row2657ok : ∀ s : OrbitMatrix.Shift, Good 2657 s := by decide +kernel
private theorem row2658ok : ∀ s : OrbitMatrix.Shift, Good 2658 s := by decide +kernel
private theorem row2659ok : ∀ s : OrbitMatrix.Shift, Good 2659 s := by decide +kernel
private theorem row2660ok : ∀ s : OrbitMatrix.Shift, Good 2660 s := by decide +kernel
private theorem row2661ok : ∀ s : OrbitMatrix.Shift, Good 2661 s := by decide +kernel
private theorem row2662ok : ∀ s : OrbitMatrix.Shift, Good 2662 s := by decide +kernel
private theorem row2663ok : ∀ s : OrbitMatrix.Shift, Good 2663 s := by decide +kernel
private theorem row2664ok : ∀ s : OrbitMatrix.Shift, Good 2664 s := by decide +kernel
private theorem row2665ok : ∀ s : OrbitMatrix.Shift, Good 2665 s := by decide +kernel
private theorem row2666ok : ∀ s : OrbitMatrix.Shift, Good 2666 s := by decide +kernel
private theorem row2667ok : ∀ s : OrbitMatrix.Shift, Good 2667 s := by decide +kernel
private theorem row2668ok : ∀ s : OrbitMatrix.Shift, Good 2668 s := by decide +kernel
private theorem row2669ok : ∀ s : OrbitMatrix.Shift, Good 2669 s := by decide +kernel
private theorem row2670ok : ∀ s : OrbitMatrix.Shift, Good 2670 s := by decide +kernel
private theorem row2671ok : ∀ s : OrbitMatrix.Shift, Good 2671 s := by decide +kernel
theorem check2656 : ∀ i, 2656 ≤ i → i < 2672 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2656ok) (singleton row2657ok)) (joinRanges (singleton row2658ok) (singleton row2659ok))) (joinRanges (joinRanges (singleton row2660ok) (singleton row2661ok)) (joinRanges (singleton row2662ok) (singleton row2663ok)))) (joinRanges (joinRanges (joinRanges (singleton row2664ok) (singleton row2665ok)) (joinRanges (singleton row2666ok) (singleton row2667ok))) (joinRanges (joinRanges (singleton row2668ok) (singleton row2669ok)) (joinRanges (singleton row2670ok) (singleton row2671ok)))))
end Folkman.Solution.RoundTwo.Record
