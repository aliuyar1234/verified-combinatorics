import Folkman.Record.Checks.Check0384
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row480ok : ∀ s : OrbitMatrix.Shift, Good 480 s := by decide +kernel
private theorem row481ok : ∀ s : OrbitMatrix.Shift, Good 481 s := by decide +kernel
private theorem row482ok : ∀ s : OrbitMatrix.Shift, Good 482 s := by decide +kernel
private theorem row483ok : ∀ s : OrbitMatrix.Shift, Good 483 s := by decide +kernel
private theorem row484ok : ∀ s : OrbitMatrix.Shift, Good 484 s := by decide +kernel
private theorem row485ok : ∀ s : OrbitMatrix.Shift, Good 485 s := by decide +kernel
private theorem row486ok : ∀ s : OrbitMatrix.Shift, Good 486 s := by decide +kernel
private theorem row487ok : ∀ s : OrbitMatrix.Shift, Good 487 s := by decide +kernel
private theorem row488ok : ∀ s : OrbitMatrix.Shift, Good 488 s := by decide +kernel
private theorem row489ok : ∀ s : OrbitMatrix.Shift, Good 489 s := by decide +kernel
private theorem row490ok : ∀ s : OrbitMatrix.Shift, Good 490 s := by decide +kernel
private theorem row491ok : ∀ s : OrbitMatrix.Shift, Good 491 s := by decide +kernel
private theorem row492ok : ∀ s : OrbitMatrix.Shift, Good 492 s := by decide +kernel
private theorem row493ok : ∀ s : OrbitMatrix.Shift, Good 493 s := by decide +kernel
private theorem row494ok : ∀ s : OrbitMatrix.Shift, Good 494 s := by decide +kernel
private theorem row495ok : ∀ s : OrbitMatrix.Shift, Good 495 s := by decide +kernel
theorem check480 : ∀ i, 480 ≤ i → i < 496 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row480ok) (singleton row481ok)) (joinRanges (singleton row482ok) (singleton row483ok))) (joinRanges (joinRanges (singleton row484ok) (singleton row485ok)) (joinRanges (singleton row486ok) (singleton row487ok)))) (joinRanges (joinRanges (joinRanges (singleton row488ok) (singleton row489ok)) (joinRanges (singleton row490ok) (singleton row491ok))) (joinRanges (joinRanges (singleton row492ok) (singleton row493ok)) (joinRanges (singleton row494ok) (singleton row495ok)))))
end Folkman.Solution.RoundTwo.Record
