import Folkman.Record.Checks.Check0512
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row608ok : ∀ s : OrbitMatrix.Shift, Good 608 s := by decide +kernel
private theorem row609ok : ∀ s : OrbitMatrix.Shift, Good 609 s := by decide +kernel
private theorem row610ok : ∀ s : OrbitMatrix.Shift, Good 610 s := by decide +kernel
private theorem row611ok : ∀ s : OrbitMatrix.Shift, Good 611 s := by decide +kernel
private theorem row612ok : ∀ s : OrbitMatrix.Shift, Good 612 s := by decide +kernel
private theorem row613ok : ∀ s : OrbitMatrix.Shift, Good 613 s := by decide +kernel
private theorem row614ok : ∀ s : OrbitMatrix.Shift, Good 614 s := by decide +kernel
private theorem row615ok : ∀ s : OrbitMatrix.Shift, Good 615 s := by decide +kernel
private theorem row616ok : ∀ s : OrbitMatrix.Shift, Good 616 s := by decide +kernel
private theorem row617ok : ∀ s : OrbitMatrix.Shift, Good 617 s := by decide +kernel
private theorem row618ok : ∀ s : OrbitMatrix.Shift, Good 618 s := by decide +kernel
private theorem row619ok : ∀ s : OrbitMatrix.Shift, Good 619 s := by decide +kernel
private theorem row620ok : ∀ s : OrbitMatrix.Shift, Good 620 s := by decide +kernel
private theorem row621ok : ∀ s : OrbitMatrix.Shift, Good 621 s := by decide +kernel
private theorem row622ok : ∀ s : OrbitMatrix.Shift, Good 622 s := by decide +kernel
private theorem row623ok : ∀ s : OrbitMatrix.Shift, Good 623 s := by decide +kernel
theorem check608 : ∀ i, 608 ≤ i → i < 624 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row608ok) (singleton row609ok)) (joinRanges (singleton row610ok) (singleton row611ok))) (joinRanges (joinRanges (singleton row612ok) (singleton row613ok)) (joinRanges (singleton row614ok) (singleton row615ok)))) (joinRanges (joinRanges (joinRanges (singleton row616ok) (singleton row617ok)) (joinRanges (singleton row618ok) (singleton row619ok))) (joinRanges (joinRanges (singleton row620ok) (singleton row621ok)) (joinRanges (singleton row622ok) (singleton row623ok)))))
end Folkman.Solution.RoundTwo.Record
