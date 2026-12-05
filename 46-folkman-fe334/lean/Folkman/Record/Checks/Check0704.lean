import Folkman.Record.Checks.Check0608
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row704ok : ∀ s : OrbitMatrix.Shift, Good 704 s := by decide +kernel
private theorem row705ok : ∀ s : OrbitMatrix.Shift, Good 705 s := by decide +kernel
private theorem row706ok : ∀ s : OrbitMatrix.Shift, Good 706 s := by decide +kernel
private theorem row707ok : ∀ s : OrbitMatrix.Shift, Good 707 s := by decide +kernel
private theorem row708ok : ∀ s : OrbitMatrix.Shift, Good 708 s := by decide +kernel
private theorem row709ok : ∀ s : OrbitMatrix.Shift, Good 709 s := by decide +kernel
private theorem row710ok : ∀ s : OrbitMatrix.Shift, Good 710 s := by decide +kernel
private theorem row711ok : ∀ s : OrbitMatrix.Shift, Good 711 s := by decide +kernel
private theorem row712ok : ∀ s : OrbitMatrix.Shift, Good 712 s := by decide +kernel
private theorem row713ok : ∀ s : OrbitMatrix.Shift, Good 713 s := by decide +kernel
private theorem row714ok : ∀ s : OrbitMatrix.Shift, Good 714 s := by decide +kernel
private theorem row715ok : ∀ s : OrbitMatrix.Shift, Good 715 s := by decide +kernel
private theorem row716ok : ∀ s : OrbitMatrix.Shift, Good 716 s := by decide +kernel
private theorem row717ok : ∀ s : OrbitMatrix.Shift, Good 717 s := by decide +kernel
private theorem row718ok : ∀ s : OrbitMatrix.Shift, Good 718 s := by decide +kernel
private theorem row719ok : ∀ s : OrbitMatrix.Shift, Good 719 s := by decide +kernel
theorem check704 : ∀ i, 704 ≤ i → i < 720 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row704ok) (singleton row705ok)) (joinRanges (singleton row706ok) (singleton row707ok))) (joinRanges (joinRanges (singleton row708ok) (singleton row709ok)) (joinRanges (singleton row710ok) (singleton row711ok)))) (joinRanges (joinRanges (joinRanges (singleton row712ok) (singleton row713ok)) (joinRanges (singleton row714ok) (singleton row715ok))) (joinRanges (joinRanges (singleton row716ok) (singleton row717ok)) (joinRanges (singleton row718ok) (singleton row719ok)))))
end Folkman.Solution.RoundTwo.Record
