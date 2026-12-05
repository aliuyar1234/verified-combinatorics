import Folkman.Record.Checks.Check2672
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2768ok : ∀ s : OrbitMatrix.Shift, Good 2768 s := by decide +kernel
private theorem row2769ok : ∀ s : OrbitMatrix.Shift, Good 2769 s := by decide +kernel
private theorem row2770ok : ∀ s : OrbitMatrix.Shift, Good 2770 s := by decide +kernel
private theorem row2771ok : ∀ s : OrbitMatrix.Shift, Good 2771 s := by decide +kernel
private theorem row2772ok : ∀ s : OrbitMatrix.Shift, Good 2772 s := by decide +kernel
private theorem row2773ok : ∀ s : OrbitMatrix.Shift, Good 2773 s := by decide +kernel
private theorem row2774ok : ∀ s : OrbitMatrix.Shift, Good 2774 s := by decide +kernel
private theorem row2775ok : ∀ s : OrbitMatrix.Shift, Good 2775 s := by decide +kernel
private theorem row2776ok : ∀ s : OrbitMatrix.Shift, Good 2776 s := by decide +kernel
private theorem row2777ok : ∀ s : OrbitMatrix.Shift, Good 2777 s := by decide +kernel
private theorem row2778ok : ∀ s : OrbitMatrix.Shift, Good 2778 s := by decide +kernel
private theorem row2779ok : ∀ s : OrbitMatrix.Shift, Good 2779 s := by decide +kernel
private theorem row2780ok : ∀ s : OrbitMatrix.Shift, Good 2780 s := by decide +kernel
private theorem row2781ok : ∀ s : OrbitMatrix.Shift, Good 2781 s := by decide +kernel
private theorem row2782ok : ∀ s : OrbitMatrix.Shift, Good 2782 s := by decide +kernel
private theorem row2783ok : ∀ s : OrbitMatrix.Shift, Good 2783 s := by decide +kernel
theorem check2768 : ∀ i, 2768 ≤ i → i < 2784 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2768ok) (singleton row2769ok)) (joinRanges (singleton row2770ok) (singleton row2771ok))) (joinRanges (joinRanges (singleton row2772ok) (singleton row2773ok)) (joinRanges (singleton row2774ok) (singleton row2775ok)))) (joinRanges (joinRanges (joinRanges (singleton row2776ok) (singleton row2777ok)) (joinRanges (singleton row2778ok) (singleton row2779ok))) (joinRanges (joinRanges (singleton row2780ok) (singleton row2781ok)) (joinRanges (singleton row2782ok) (singleton row2783ok)))))
end Folkman.Solution.RoundTwo.Record
