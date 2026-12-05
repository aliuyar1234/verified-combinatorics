import Folkman.Record.Checks.Check2512
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2608ok : ∀ s : OrbitMatrix.Shift, Good 2608 s := by decide +kernel
private theorem row2609ok : ∀ s : OrbitMatrix.Shift, Good 2609 s := by decide +kernel
private theorem row2610ok : ∀ s : OrbitMatrix.Shift, Good 2610 s := by decide +kernel
private theorem row2611ok : ∀ s : OrbitMatrix.Shift, Good 2611 s := by decide +kernel
private theorem row2612ok : ∀ s : OrbitMatrix.Shift, Good 2612 s := by decide +kernel
private theorem row2613ok : ∀ s : OrbitMatrix.Shift, Good 2613 s := by decide +kernel
private theorem row2614ok : ∀ s : OrbitMatrix.Shift, Good 2614 s := by decide +kernel
private theorem row2615ok : ∀ s : OrbitMatrix.Shift, Good 2615 s := by decide +kernel
private theorem row2616ok : ∀ s : OrbitMatrix.Shift, Good 2616 s := by decide +kernel
private theorem row2617ok : ∀ s : OrbitMatrix.Shift, Good 2617 s := by decide +kernel
private theorem row2618ok : ∀ s : OrbitMatrix.Shift, Good 2618 s := by decide +kernel
private theorem row2619ok : ∀ s : OrbitMatrix.Shift, Good 2619 s := by decide +kernel
private theorem row2620ok : ∀ s : OrbitMatrix.Shift, Good 2620 s := by decide +kernel
private theorem row2621ok : ∀ s : OrbitMatrix.Shift, Good 2621 s := by decide +kernel
private theorem row2622ok : ∀ s : OrbitMatrix.Shift, Good 2622 s := by decide +kernel
private theorem row2623ok : ∀ s : OrbitMatrix.Shift, Good 2623 s := by decide +kernel
theorem check2608 : ∀ i, 2608 ≤ i → i < 2624 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2608ok) (singleton row2609ok)) (joinRanges (singleton row2610ok) (singleton row2611ok))) (joinRanges (joinRanges (singleton row2612ok) (singleton row2613ok)) (joinRanges (singleton row2614ok) (singleton row2615ok)))) (joinRanges (joinRanges (joinRanges (singleton row2616ok) (singleton row2617ok)) (joinRanges (singleton row2618ok) (singleton row2619ok))) (joinRanges (joinRanges (singleton row2620ok) (singleton row2621ok)) (joinRanges (singleton row2622ok) (singleton row2623ok)))))
end Folkman.Solution.RoundTwo.Record
