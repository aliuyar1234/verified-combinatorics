import Folkman.Record.Checks.Check0576
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row672ok : ∀ s : OrbitMatrix.Shift, Good 672 s := by decide +kernel
private theorem row673ok : ∀ s : OrbitMatrix.Shift, Good 673 s := by decide +kernel
private theorem row674ok : ∀ s : OrbitMatrix.Shift, Good 674 s := by decide +kernel
private theorem row675ok : ∀ s : OrbitMatrix.Shift, Good 675 s := by decide +kernel
private theorem row676ok : ∀ s : OrbitMatrix.Shift, Good 676 s := by decide +kernel
private theorem row677ok : ∀ s : OrbitMatrix.Shift, Good 677 s := by decide +kernel
private theorem row678ok : ∀ s : OrbitMatrix.Shift, Good 678 s := by decide +kernel
private theorem row679ok : ∀ s : OrbitMatrix.Shift, Good 679 s := by decide +kernel
private theorem row680ok : ∀ s : OrbitMatrix.Shift, Good 680 s := by decide +kernel
private theorem row681ok : ∀ s : OrbitMatrix.Shift, Good 681 s := by decide +kernel
private theorem row682ok : ∀ s : OrbitMatrix.Shift, Good 682 s := by decide +kernel
private theorem row683ok : ∀ s : OrbitMatrix.Shift, Good 683 s := by decide +kernel
private theorem row684ok : ∀ s : OrbitMatrix.Shift, Good 684 s := by decide +kernel
private theorem row685ok : ∀ s : OrbitMatrix.Shift, Good 685 s := by decide +kernel
private theorem row686ok : ∀ s : OrbitMatrix.Shift, Good 686 s := by decide +kernel
private theorem row687ok : ∀ s : OrbitMatrix.Shift, Good 687 s := by decide +kernel
theorem check672 : ∀ i, 672 ≤ i → i < 688 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row672ok) (singleton row673ok)) (joinRanges (singleton row674ok) (singleton row675ok))) (joinRanges (joinRanges (singleton row676ok) (singleton row677ok)) (joinRanges (singleton row678ok) (singleton row679ok)))) (joinRanges (joinRanges (joinRanges (singleton row680ok) (singleton row681ok)) (joinRanges (singleton row682ok) (singleton row683ok))) (joinRanges (joinRanges (singleton row684ok) (singleton row685ok)) (joinRanges (singleton row686ok) (singleton row687ok)))))
end Folkman.Solution.RoundTwo.Record
