import Folkman.Record.Checks.Check2688
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2784ok : ∀ s : OrbitMatrix.Shift, Good 2784 s := by decide +kernel
private theorem row2785ok : ∀ s : OrbitMatrix.Shift, Good 2785 s := by decide +kernel
private theorem row2786ok : ∀ s : OrbitMatrix.Shift, Good 2786 s := by decide +kernel
private theorem row2787ok : ∀ s : OrbitMatrix.Shift, Good 2787 s := by decide +kernel
private theorem row2788ok : ∀ s : OrbitMatrix.Shift, Good 2788 s := by decide +kernel
private theorem row2789ok : ∀ s : OrbitMatrix.Shift, Good 2789 s := by decide +kernel
private theorem row2790ok : ∀ s : OrbitMatrix.Shift, Good 2790 s := by decide +kernel
private theorem row2791ok : ∀ s : OrbitMatrix.Shift, Good 2791 s := by decide +kernel
private theorem row2792ok : ∀ s : OrbitMatrix.Shift, Good 2792 s := by decide +kernel
private theorem row2793ok : ∀ s : OrbitMatrix.Shift, Good 2793 s := by decide +kernel
private theorem row2794ok : ∀ s : OrbitMatrix.Shift, Good 2794 s := by decide +kernel
private theorem row2795ok : ∀ s : OrbitMatrix.Shift, Good 2795 s := by decide +kernel
private theorem row2796ok : ∀ s : OrbitMatrix.Shift, Good 2796 s := by decide +kernel
private theorem row2797ok : ∀ s : OrbitMatrix.Shift, Good 2797 s := by decide +kernel
private theorem row2798ok : ∀ s : OrbitMatrix.Shift, Good 2798 s := by decide +kernel
private theorem row2799ok : ∀ s : OrbitMatrix.Shift, Good 2799 s := by decide +kernel
theorem check2784 : ∀ i, 2784 ≤ i → i < 2800 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2784ok) (singleton row2785ok)) (joinRanges (singleton row2786ok) (singleton row2787ok))) (joinRanges (joinRanges (singleton row2788ok) (singleton row2789ok)) (joinRanges (singleton row2790ok) (singleton row2791ok)))) (joinRanges (joinRanges (joinRanges (singleton row2792ok) (singleton row2793ok)) (joinRanges (singleton row2794ok) (singleton row2795ok))) (joinRanges (joinRanges (singleton row2796ok) (singleton row2797ok)) (joinRanges (singleton row2798ok) (singleton row2799ok)))))
end Folkman.Solution.RoundTwo.Record
