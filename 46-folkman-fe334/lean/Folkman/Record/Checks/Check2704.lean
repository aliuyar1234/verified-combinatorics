import Folkman.Record.Checks.Check2608
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2704ok : ∀ s : OrbitMatrix.Shift, Good 2704 s := by decide +kernel
private theorem row2705ok : ∀ s : OrbitMatrix.Shift, Good 2705 s := by decide +kernel
private theorem row2706ok : ∀ s : OrbitMatrix.Shift, Good 2706 s := by decide +kernel
private theorem row2707ok : ∀ s : OrbitMatrix.Shift, Good 2707 s := by decide +kernel
private theorem row2708ok : ∀ s : OrbitMatrix.Shift, Good 2708 s := by decide +kernel
private theorem row2709ok : ∀ s : OrbitMatrix.Shift, Good 2709 s := by decide +kernel
private theorem row2710ok : ∀ s : OrbitMatrix.Shift, Good 2710 s := by decide +kernel
private theorem row2711ok : ∀ s : OrbitMatrix.Shift, Good 2711 s := by decide +kernel
private theorem row2712ok : ∀ s : OrbitMatrix.Shift, Good 2712 s := by decide +kernel
private theorem row2713ok : ∀ s : OrbitMatrix.Shift, Good 2713 s := by decide +kernel
private theorem row2714ok : ∀ s : OrbitMatrix.Shift, Good 2714 s := by decide +kernel
private theorem row2715ok : ∀ s : OrbitMatrix.Shift, Good 2715 s := by decide +kernel
private theorem row2716ok : ∀ s : OrbitMatrix.Shift, Good 2716 s := by decide +kernel
private theorem row2717ok : ∀ s : OrbitMatrix.Shift, Good 2717 s := by decide +kernel
private theorem row2718ok : ∀ s : OrbitMatrix.Shift, Good 2718 s := by decide +kernel
private theorem row2719ok : ∀ s : OrbitMatrix.Shift, Good 2719 s := by decide +kernel
theorem check2704 : ∀ i, 2704 ≤ i → i < 2720 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2704ok) (singleton row2705ok)) (joinRanges (singleton row2706ok) (singleton row2707ok))) (joinRanges (joinRanges (singleton row2708ok) (singleton row2709ok)) (joinRanges (singleton row2710ok) (singleton row2711ok)))) (joinRanges (joinRanges (joinRanges (singleton row2712ok) (singleton row2713ok)) (joinRanges (singleton row2714ok) (singleton row2715ok))) (joinRanges (joinRanges (singleton row2716ok) (singleton row2717ok)) (joinRanges (singleton row2718ok) (singleton row2719ok)))))
end Folkman.Solution.RoundTwo.Record
