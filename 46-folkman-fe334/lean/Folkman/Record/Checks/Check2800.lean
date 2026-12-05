import Folkman.Record.Checks.Check2704
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2800ok : ∀ s : OrbitMatrix.Shift, Good 2800 s := by decide +kernel
private theorem row2801ok : ∀ s : OrbitMatrix.Shift, Good 2801 s := by decide +kernel
private theorem row2802ok : ∀ s : OrbitMatrix.Shift, Good 2802 s := by decide +kernel
private theorem row2803ok : ∀ s : OrbitMatrix.Shift, Good 2803 s := by decide +kernel
private theorem row2804ok : ∀ s : OrbitMatrix.Shift, Good 2804 s := by decide +kernel
private theorem row2805ok : ∀ s : OrbitMatrix.Shift, Good 2805 s := by decide +kernel
private theorem row2806ok : ∀ s : OrbitMatrix.Shift, Good 2806 s := by decide +kernel
private theorem row2807ok : ∀ s : OrbitMatrix.Shift, Good 2807 s := by decide +kernel
private theorem row2808ok : ∀ s : OrbitMatrix.Shift, Good 2808 s := by decide +kernel
private theorem row2809ok : ∀ s : OrbitMatrix.Shift, Good 2809 s := by decide +kernel
private theorem row2810ok : ∀ s : OrbitMatrix.Shift, Good 2810 s := by decide +kernel
private theorem row2811ok : ∀ s : OrbitMatrix.Shift, Good 2811 s := by decide +kernel
private theorem row2812ok : ∀ s : OrbitMatrix.Shift, Good 2812 s := by decide +kernel
private theorem row2813ok : ∀ s : OrbitMatrix.Shift, Good 2813 s := by decide +kernel
private theorem row2814ok : ∀ s : OrbitMatrix.Shift, Good 2814 s := by decide +kernel
private theorem row2815ok : ∀ s : OrbitMatrix.Shift, Good 2815 s := by decide +kernel
theorem check2800 : ∀ i, 2800 ≤ i → i < 2816 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2800ok) (singleton row2801ok)) (joinRanges (singleton row2802ok) (singleton row2803ok))) (joinRanges (joinRanges (singleton row2804ok) (singleton row2805ok)) (joinRanges (singleton row2806ok) (singleton row2807ok)))) (joinRanges (joinRanges (joinRanges (singleton row2808ok) (singleton row2809ok)) (joinRanges (singleton row2810ok) (singleton row2811ok))) (joinRanges (joinRanges (singleton row2812ok) (singleton row2813ok)) (joinRanges (singleton row2814ok) (singleton row2815ok)))))
end Folkman.Solution.RoundTwo.Record
