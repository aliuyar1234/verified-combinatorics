import Folkman.Record.Checks.Check0640
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row736ok : ∀ s : OrbitMatrix.Shift, Good 736 s := by decide +kernel
private theorem row737ok : ∀ s : OrbitMatrix.Shift, Good 737 s := by decide +kernel
private theorem row738ok : ∀ s : OrbitMatrix.Shift, Good 738 s := by decide +kernel
private theorem row739ok : ∀ s : OrbitMatrix.Shift, Good 739 s := by decide +kernel
private theorem row740ok : ∀ s : OrbitMatrix.Shift, Good 740 s := by decide +kernel
private theorem row741ok : ∀ s : OrbitMatrix.Shift, Good 741 s := by decide +kernel
private theorem row742ok : ∀ s : OrbitMatrix.Shift, Good 742 s := by decide +kernel
private theorem row743ok : ∀ s : OrbitMatrix.Shift, Good 743 s := by decide +kernel
private theorem row744ok : ∀ s : OrbitMatrix.Shift, Good 744 s := by decide +kernel
private theorem row745ok : ∀ s : OrbitMatrix.Shift, Good 745 s := by decide +kernel
private theorem row746ok : ∀ s : OrbitMatrix.Shift, Good 746 s := by decide +kernel
private theorem row747ok : ∀ s : OrbitMatrix.Shift, Good 747 s := by decide +kernel
private theorem row748ok : ∀ s : OrbitMatrix.Shift, Good 748 s := by decide +kernel
private theorem row749ok : ∀ s : OrbitMatrix.Shift, Good 749 s := by decide +kernel
private theorem row750ok : ∀ s : OrbitMatrix.Shift, Good 750 s := by decide +kernel
private theorem row751ok : ∀ s : OrbitMatrix.Shift, Good 751 s := by decide +kernel
theorem check736 : ∀ i, 736 ≤ i → i < 752 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row736ok) (singleton row737ok)) (joinRanges (singleton row738ok) (singleton row739ok))) (joinRanges (joinRanges (singleton row740ok) (singleton row741ok)) (joinRanges (singleton row742ok) (singleton row743ok)))) (joinRanges (joinRanges (joinRanges (singleton row744ok) (singleton row745ok)) (joinRanges (singleton row746ok) (singleton row747ok))) (joinRanges (joinRanges (singleton row748ok) (singleton row749ok)) (joinRanges (singleton row750ok) (singleton row751ok)))))
end Folkman.Solution.RoundTwo.Record
