import Folkman.Record.Checks.Check0672
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row768ok : ∀ s : OrbitMatrix.Shift, Good 768 s := by decide +kernel
private theorem row769ok : ∀ s : OrbitMatrix.Shift, Good 769 s := by decide +kernel
private theorem row770ok : ∀ s : OrbitMatrix.Shift, Good 770 s := by decide +kernel
private theorem row771ok : ∀ s : OrbitMatrix.Shift, Good 771 s := by decide +kernel
private theorem row772ok : ∀ s : OrbitMatrix.Shift, Good 772 s := by decide +kernel
private theorem row773ok : ∀ s : OrbitMatrix.Shift, Good 773 s := by decide +kernel
private theorem row774ok : ∀ s : OrbitMatrix.Shift, Good 774 s := by decide +kernel
private theorem row775ok : ∀ s : OrbitMatrix.Shift, Good 775 s := by decide +kernel
private theorem row776ok : ∀ s : OrbitMatrix.Shift, Good 776 s := by decide +kernel
private theorem row777ok : ∀ s : OrbitMatrix.Shift, Good 777 s := by decide +kernel
private theorem row778ok : ∀ s : OrbitMatrix.Shift, Good 778 s := by decide +kernel
private theorem row779ok : ∀ s : OrbitMatrix.Shift, Good 779 s := by decide +kernel
private theorem row780ok : ∀ s : OrbitMatrix.Shift, Good 780 s := by decide +kernel
private theorem row781ok : ∀ s : OrbitMatrix.Shift, Good 781 s := by decide +kernel
private theorem row782ok : ∀ s : OrbitMatrix.Shift, Good 782 s := by decide +kernel
private theorem row783ok : ∀ s : OrbitMatrix.Shift, Good 783 s := by decide +kernel
theorem check768 : ∀ i, 768 ≤ i → i < 784 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row768ok) (singleton row769ok)) (joinRanges (singleton row770ok) (singleton row771ok))) (joinRanges (joinRanges (singleton row772ok) (singleton row773ok)) (joinRanges (singleton row774ok) (singleton row775ok)))) (joinRanges (joinRanges (joinRanges (singleton row776ok) (singleton row777ok)) (joinRanges (singleton row778ok) (singleton row779ok))) (joinRanges (joinRanges (singleton row780ok) (singleton row781ok)) (joinRanges (singleton row782ok) (singleton row783ok)))))
end Folkman.Solution.RoundTwo.Record
