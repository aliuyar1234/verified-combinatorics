import Folkman.Record.Checks.Check0544
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row640ok : ∀ s : OrbitMatrix.Shift, Good 640 s := by decide +kernel
private theorem row641ok : ∀ s : OrbitMatrix.Shift, Good 641 s := by decide +kernel
private theorem row642ok : ∀ s : OrbitMatrix.Shift, Good 642 s := by decide +kernel
private theorem row643ok : ∀ s : OrbitMatrix.Shift, Good 643 s := by decide +kernel
private theorem row644ok : ∀ s : OrbitMatrix.Shift, Good 644 s := by decide +kernel
private theorem row645ok : ∀ s : OrbitMatrix.Shift, Good 645 s := by decide +kernel
private theorem row646ok : ∀ s : OrbitMatrix.Shift, Good 646 s := by decide +kernel
private theorem row647ok : ∀ s : OrbitMatrix.Shift, Good 647 s := by decide +kernel
private theorem row648ok : ∀ s : OrbitMatrix.Shift, Good 648 s := by decide +kernel
private theorem row649ok : ∀ s : OrbitMatrix.Shift, Good 649 s := by decide +kernel
private theorem row650ok : ∀ s : OrbitMatrix.Shift, Good 650 s := by decide +kernel
private theorem row651ok : ∀ s : OrbitMatrix.Shift, Good 651 s := by decide +kernel
private theorem row652ok : ∀ s : OrbitMatrix.Shift, Good 652 s := by decide +kernel
private theorem row653ok : ∀ s : OrbitMatrix.Shift, Good 653 s := by decide +kernel
private theorem row654ok : ∀ s : OrbitMatrix.Shift, Good 654 s := by decide +kernel
private theorem row655ok : ∀ s : OrbitMatrix.Shift, Good 655 s := by decide +kernel
theorem check640 : ∀ i, 640 ≤ i → i < 656 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row640ok) (singleton row641ok)) (joinRanges (singleton row642ok) (singleton row643ok))) (joinRanges (joinRanges (singleton row644ok) (singleton row645ok)) (joinRanges (singleton row646ok) (singleton row647ok)))) (joinRanges (joinRanges (joinRanges (singleton row648ok) (singleton row649ok)) (joinRanges (singleton row650ok) (singleton row651ok))) (joinRanges (joinRanges (singleton row652ok) (singleton row653ok)) (joinRanges (singleton row654ok) (singleton row655ok)))))
end Folkman.Solution.RoundTwo.Record
