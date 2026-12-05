import Folkman.Record.Checks.Check0464
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row560ok : ∀ s : OrbitMatrix.Shift, Good 560 s := by decide +kernel
private theorem row561ok : ∀ s : OrbitMatrix.Shift, Good 561 s := by decide +kernel
private theorem row562ok : ∀ s : OrbitMatrix.Shift, Good 562 s := by decide +kernel
private theorem row563ok : ∀ s : OrbitMatrix.Shift, Good 563 s := by decide +kernel
private theorem row564ok : ∀ s : OrbitMatrix.Shift, Good 564 s := by decide +kernel
private theorem row565ok : ∀ s : OrbitMatrix.Shift, Good 565 s := by decide +kernel
private theorem row566ok : ∀ s : OrbitMatrix.Shift, Good 566 s := by decide +kernel
private theorem row567ok : ∀ s : OrbitMatrix.Shift, Good 567 s := by decide +kernel
private theorem row568ok : ∀ s : OrbitMatrix.Shift, Good 568 s := by decide +kernel
private theorem row569ok : ∀ s : OrbitMatrix.Shift, Good 569 s := by decide +kernel
private theorem row570ok : ∀ s : OrbitMatrix.Shift, Good 570 s := by decide +kernel
private theorem row571ok : ∀ s : OrbitMatrix.Shift, Good 571 s := by decide +kernel
private theorem row572ok : ∀ s : OrbitMatrix.Shift, Good 572 s := by decide +kernel
private theorem row573ok : ∀ s : OrbitMatrix.Shift, Good 573 s := by decide +kernel
private theorem row574ok : ∀ s : OrbitMatrix.Shift, Good 574 s := by decide +kernel
private theorem row575ok : ∀ s : OrbitMatrix.Shift, Good 575 s := by decide +kernel
theorem check560 : ∀ i, 560 ≤ i → i < 576 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row560ok) (singleton row561ok)) (joinRanges (singleton row562ok) (singleton row563ok))) (joinRanges (joinRanges (singleton row564ok) (singleton row565ok)) (joinRanges (singleton row566ok) (singleton row567ok)))) (joinRanges (joinRanges (joinRanges (singleton row568ok) (singleton row569ok)) (joinRanges (singleton row570ok) (singleton row571ok))) (joinRanges (joinRanges (singleton row572ok) (singleton row573ok)) (joinRanges (singleton row574ok) (singleton row575ok)))))
end Folkman.Solution.RoundTwo.Record
