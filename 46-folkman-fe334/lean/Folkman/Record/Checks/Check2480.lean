import Folkman.Record.Checks.Check2384
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2480ok : ∀ s : OrbitMatrix.Shift, Good 2480 s := by decide +kernel
private theorem row2481ok : ∀ s : OrbitMatrix.Shift, Good 2481 s := by decide +kernel
private theorem row2482ok : ∀ s : OrbitMatrix.Shift, Good 2482 s := by decide +kernel
private theorem row2483ok : ∀ s : OrbitMatrix.Shift, Good 2483 s := by decide +kernel
private theorem row2484ok : ∀ s : OrbitMatrix.Shift, Good 2484 s := by decide +kernel
private theorem row2485ok : ∀ s : OrbitMatrix.Shift, Good 2485 s := by decide +kernel
private theorem row2486ok : ∀ s : OrbitMatrix.Shift, Good 2486 s := by decide +kernel
private theorem row2487ok : ∀ s : OrbitMatrix.Shift, Good 2487 s := by decide +kernel
private theorem row2488ok : ∀ s : OrbitMatrix.Shift, Good 2488 s := by decide +kernel
private theorem row2489ok : ∀ s : OrbitMatrix.Shift, Good 2489 s := by decide +kernel
private theorem row2490ok : ∀ s : OrbitMatrix.Shift, Good 2490 s := by decide +kernel
private theorem row2491ok : ∀ s : OrbitMatrix.Shift, Good 2491 s := by decide +kernel
private theorem row2492ok : ∀ s : OrbitMatrix.Shift, Good 2492 s := by decide +kernel
private theorem row2493ok : ∀ s : OrbitMatrix.Shift, Good 2493 s := by decide +kernel
private theorem row2494ok : ∀ s : OrbitMatrix.Shift, Good 2494 s := by decide +kernel
private theorem row2495ok : ∀ s : OrbitMatrix.Shift, Good 2495 s := by decide +kernel
theorem check2480 : ∀ i, 2480 ≤ i → i < 2496 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2480ok) (singleton row2481ok)) (joinRanges (singleton row2482ok) (singleton row2483ok))) (joinRanges (joinRanges (singleton row2484ok) (singleton row2485ok)) (joinRanges (singleton row2486ok) (singleton row2487ok)))) (joinRanges (joinRanges (joinRanges (singleton row2488ok) (singleton row2489ok)) (joinRanges (singleton row2490ok) (singleton row2491ok))) (joinRanges (joinRanges (singleton row2492ok) (singleton row2493ok)) (joinRanges (singleton row2494ok) (singleton row2495ok)))))
end Folkman.Solution.RoundTwo.Record
