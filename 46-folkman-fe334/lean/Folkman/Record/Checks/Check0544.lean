import Folkman.Record.Checks.Check0448
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row544ok : ∀ s : OrbitMatrix.Shift, Good 544 s := by decide +kernel
private theorem row545ok : ∀ s : OrbitMatrix.Shift, Good 545 s := by decide +kernel
private theorem row546ok : ∀ s : OrbitMatrix.Shift, Good 546 s := by decide +kernel
private theorem row547ok : ∀ s : OrbitMatrix.Shift, Good 547 s := by decide +kernel
private theorem row548ok : ∀ s : OrbitMatrix.Shift, Good 548 s := by decide +kernel
private theorem row549ok : ∀ s : OrbitMatrix.Shift, Good 549 s := by decide +kernel
private theorem row550ok : ∀ s : OrbitMatrix.Shift, Good 550 s := by decide +kernel
private theorem row551ok : ∀ s : OrbitMatrix.Shift, Good 551 s := by decide +kernel
private theorem row552ok : ∀ s : OrbitMatrix.Shift, Good 552 s := by decide +kernel
private theorem row553ok : ∀ s : OrbitMatrix.Shift, Good 553 s := by decide +kernel
private theorem row554ok : ∀ s : OrbitMatrix.Shift, Good 554 s := by decide +kernel
private theorem row555ok : ∀ s : OrbitMatrix.Shift, Good 555 s := by decide +kernel
private theorem row556ok : ∀ s : OrbitMatrix.Shift, Good 556 s := by decide +kernel
private theorem row557ok : ∀ s : OrbitMatrix.Shift, Good 557 s := by decide +kernel
private theorem row558ok : ∀ s : OrbitMatrix.Shift, Good 558 s := by decide +kernel
private theorem row559ok : ∀ s : OrbitMatrix.Shift, Good 559 s := by decide +kernel
theorem check544 : ∀ i, 544 ≤ i → i < 560 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row544ok) (singleton row545ok)) (joinRanges (singleton row546ok) (singleton row547ok))) (joinRanges (joinRanges (singleton row548ok) (singleton row549ok)) (joinRanges (singleton row550ok) (singleton row551ok)))) (joinRanges (joinRanges (joinRanges (singleton row552ok) (singleton row553ok)) (joinRanges (singleton row554ok) (singleton row555ok))) (joinRanges (joinRanges (singleton row556ok) (singleton row557ok)) (joinRanges (singleton row558ok) (singleton row559ok)))))
end Folkman.Solution.RoundTwo.Record
