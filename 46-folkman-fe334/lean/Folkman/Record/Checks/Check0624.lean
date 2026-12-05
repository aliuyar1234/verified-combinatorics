import Folkman.Record.Checks.Check0528
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row624ok : ∀ s : OrbitMatrix.Shift, Good 624 s := by decide +kernel
private theorem row625ok : ∀ s : OrbitMatrix.Shift, Good 625 s := by decide +kernel
private theorem row626ok : ∀ s : OrbitMatrix.Shift, Good 626 s := by decide +kernel
private theorem row627ok : ∀ s : OrbitMatrix.Shift, Good 627 s := by decide +kernel
private theorem row628ok : ∀ s : OrbitMatrix.Shift, Good 628 s := by decide +kernel
private theorem row629ok : ∀ s : OrbitMatrix.Shift, Good 629 s := by decide +kernel
private theorem row630ok : ∀ s : OrbitMatrix.Shift, Good 630 s := by decide +kernel
private theorem row631ok : ∀ s : OrbitMatrix.Shift, Good 631 s := by decide +kernel
private theorem row632ok : ∀ s : OrbitMatrix.Shift, Good 632 s := by decide +kernel
private theorem row633ok : ∀ s : OrbitMatrix.Shift, Good 633 s := by decide +kernel
private theorem row634ok : ∀ s : OrbitMatrix.Shift, Good 634 s := by decide +kernel
private theorem row635ok : ∀ s : OrbitMatrix.Shift, Good 635 s := by decide +kernel
private theorem row636ok : ∀ s : OrbitMatrix.Shift, Good 636 s := by decide +kernel
private theorem row637ok : ∀ s : OrbitMatrix.Shift, Good 637 s := by decide +kernel
private theorem row638ok : ∀ s : OrbitMatrix.Shift, Good 638 s := by decide +kernel
private theorem row639ok : ∀ s : OrbitMatrix.Shift, Good 639 s := by decide +kernel
theorem check624 : ∀ i, 624 ≤ i → i < 640 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row624ok) (singleton row625ok)) (joinRanges (singleton row626ok) (singleton row627ok))) (joinRanges (joinRanges (singleton row628ok) (singleton row629ok)) (joinRanges (singleton row630ok) (singleton row631ok)))) (joinRanges (joinRanges (joinRanges (singleton row632ok) (singleton row633ok)) (joinRanges (singleton row634ok) (singleton row635ok))) (joinRanges (joinRanges (singleton row636ok) (singleton row637ok)) (joinRanges (singleton row638ok) (singleton row639ok)))))
end Folkman.Solution.RoundTwo.Record
