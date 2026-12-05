import Folkman.Record.Checks.Check0560
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row656ok : ∀ s : OrbitMatrix.Shift, Good 656 s := by decide +kernel
private theorem row657ok : ∀ s : OrbitMatrix.Shift, Good 657 s := by decide +kernel
private theorem row658ok : ∀ s : OrbitMatrix.Shift, Good 658 s := by decide +kernel
private theorem row659ok : ∀ s : OrbitMatrix.Shift, Good 659 s := by decide +kernel
private theorem row660ok : ∀ s : OrbitMatrix.Shift, Good 660 s := by decide +kernel
private theorem row661ok : ∀ s : OrbitMatrix.Shift, Good 661 s := by decide +kernel
private theorem row662ok : ∀ s : OrbitMatrix.Shift, Good 662 s := by decide +kernel
private theorem row663ok : ∀ s : OrbitMatrix.Shift, Good 663 s := by decide +kernel
private theorem row664ok : ∀ s : OrbitMatrix.Shift, Good 664 s := by decide +kernel
private theorem row665ok : ∀ s : OrbitMatrix.Shift, Good 665 s := by decide +kernel
private theorem row666ok : ∀ s : OrbitMatrix.Shift, Good 666 s := by decide +kernel
private theorem row667ok : ∀ s : OrbitMatrix.Shift, Good 667 s := by decide +kernel
private theorem row668ok : ∀ s : OrbitMatrix.Shift, Good 668 s := by decide +kernel
private theorem row669ok : ∀ s : OrbitMatrix.Shift, Good 669 s := by decide +kernel
private theorem row670ok : ∀ s : OrbitMatrix.Shift, Good 670 s := by decide +kernel
private theorem row671ok : ∀ s : OrbitMatrix.Shift, Good 671 s := by decide +kernel
theorem check656 : ∀ i, 656 ≤ i → i < 672 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row656ok) (singleton row657ok)) (joinRanges (singleton row658ok) (singleton row659ok))) (joinRanges (joinRanges (singleton row660ok) (singleton row661ok)) (joinRanges (singleton row662ok) (singleton row663ok)))) (joinRanges (joinRanges (joinRanges (singleton row664ok) (singleton row665ok)) (joinRanges (singleton row666ok) (singleton row667ok))) (joinRanges (joinRanges (singleton row668ok) (singleton row669ok)) (joinRanges (singleton row670ok) (singleton row671ok)))))
end Folkman.Solution.RoundTwo.Record
