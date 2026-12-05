import Folkman.Record.Checks.Check0688
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row784ok : ∀ s : OrbitMatrix.Shift, Good 784 s := by decide +kernel
private theorem row785ok : ∀ s : OrbitMatrix.Shift, Good 785 s := by decide +kernel
private theorem row786ok : ∀ s : OrbitMatrix.Shift, Good 786 s := by decide +kernel
private theorem row787ok : ∀ s : OrbitMatrix.Shift, Good 787 s := by decide +kernel
private theorem row788ok : ∀ s : OrbitMatrix.Shift, Good 788 s := by decide +kernel
private theorem row789ok : ∀ s : OrbitMatrix.Shift, Good 789 s := by decide +kernel
private theorem row790ok : ∀ s : OrbitMatrix.Shift, Good 790 s := by decide +kernel
private theorem row791ok : ∀ s : OrbitMatrix.Shift, Good 791 s := by decide +kernel
private theorem row792ok : ∀ s : OrbitMatrix.Shift, Good 792 s := by decide +kernel
private theorem row793ok : ∀ s : OrbitMatrix.Shift, Good 793 s := by decide +kernel
private theorem row794ok : ∀ s : OrbitMatrix.Shift, Good 794 s := by decide +kernel
private theorem row795ok : ∀ s : OrbitMatrix.Shift, Good 795 s := by decide +kernel
private theorem row796ok : ∀ s : OrbitMatrix.Shift, Good 796 s := by decide +kernel
private theorem row797ok : ∀ s : OrbitMatrix.Shift, Good 797 s := by decide +kernel
private theorem row798ok : ∀ s : OrbitMatrix.Shift, Good 798 s := by decide +kernel
private theorem row799ok : ∀ s : OrbitMatrix.Shift, Good 799 s := by decide +kernel
theorem check784 : ∀ i, 784 ≤ i → i < 800 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row784ok) (singleton row785ok)) (joinRanges (singleton row786ok) (singleton row787ok))) (joinRanges (joinRanges (singleton row788ok) (singleton row789ok)) (joinRanges (singleton row790ok) (singleton row791ok)))) (joinRanges (joinRanges (joinRanges (singleton row792ok) (singleton row793ok)) (joinRanges (singleton row794ok) (singleton row795ok))) (joinRanges (joinRanges (singleton row796ok) (singleton row797ok)) (joinRanges (singleton row798ok) (singleton row799ok)))))
end Folkman.Solution.RoundTwo.Record
