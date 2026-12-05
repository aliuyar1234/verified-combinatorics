import Folkman.Record.Checks.Check0432
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row528ok : ∀ s : OrbitMatrix.Shift, Good 528 s := by decide +kernel
private theorem row529ok : ∀ s : OrbitMatrix.Shift, Good 529 s := by decide +kernel
private theorem row530ok : ∀ s : OrbitMatrix.Shift, Good 530 s := by decide +kernel
private theorem row531ok : ∀ s : OrbitMatrix.Shift, Good 531 s := by decide +kernel
private theorem row532ok : ∀ s : OrbitMatrix.Shift, Good 532 s := by decide +kernel
private theorem row533ok : ∀ s : OrbitMatrix.Shift, Good 533 s := by decide +kernel
private theorem row534ok : ∀ s : OrbitMatrix.Shift, Good 534 s := by decide +kernel
private theorem row535ok : ∀ s : OrbitMatrix.Shift, Good 535 s := by decide +kernel
private theorem row536ok : ∀ s : OrbitMatrix.Shift, Good 536 s := by decide +kernel
private theorem row537ok : ∀ s : OrbitMatrix.Shift, Good 537 s := by decide +kernel
private theorem row538ok : ∀ s : OrbitMatrix.Shift, Good 538 s := by decide +kernel
private theorem row539ok : ∀ s : OrbitMatrix.Shift, Good 539 s := by decide +kernel
private theorem row540ok : ∀ s : OrbitMatrix.Shift, Good 540 s := by decide +kernel
private theorem row541ok : ∀ s : OrbitMatrix.Shift, Good 541 s := by decide +kernel
private theorem row542ok : ∀ s : OrbitMatrix.Shift, Good 542 s := by decide +kernel
private theorem row543ok : ∀ s : OrbitMatrix.Shift, Good 543 s := by decide +kernel
theorem check528 : ∀ i, 528 ≤ i → i < 544 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row528ok) (singleton row529ok)) (joinRanges (singleton row530ok) (singleton row531ok))) (joinRanges (joinRanges (singleton row532ok) (singleton row533ok)) (joinRanges (singleton row534ok) (singleton row535ok)))) (joinRanges (joinRanges (joinRanges (singleton row536ok) (singleton row537ok)) (joinRanges (singleton row538ok) (singleton row539ok))) (joinRanges (joinRanges (singleton row540ok) (singleton row541ok)) (joinRanges (singleton row542ok) (singleton row543ok)))))
end Folkman.Solution.RoundTwo.Record
