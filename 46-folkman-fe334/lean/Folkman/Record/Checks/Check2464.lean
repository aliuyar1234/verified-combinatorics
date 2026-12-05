import Folkman.Record.Checks.Check2368
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2464ok : ∀ s : OrbitMatrix.Shift, Good 2464 s := by decide +kernel
private theorem row2465ok : ∀ s : OrbitMatrix.Shift, Good 2465 s := by decide +kernel
private theorem row2466ok : ∀ s : OrbitMatrix.Shift, Good 2466 s := by decide +kernel
private theorem row2467ok : ∀ s : OrbitMatrix.Shift, Good 2467 s := by decide +kernel
private theorem row2468ok : ∀ s : OrbitMatrix.Shift, Good 2468 s := by decide +kernel
private theorem row2469ok : ∀ s : OrbitMatrix.Shift, Good 2469 s := by decide +kernel
private theorem row2470ok : ∀ s : OrbitMatrix.Shift, Good 2470 s := by decide +kernel
private theorem row2471ok : ∀ s : OrbitMatrix.Shift, Good 2471 s := by decide +kernel
private theorem row2472ok : ∀ s : OrbitMatrix.Shift, Good 2472 s := by decide +kernel
private theorem row2473ok : ∀ s : OrbitMatrix.Shift, Good 2473 s := by decide +kernel
private theorem row2474ok : ∀ s : OrbitMatrix.Shift, Good 2474 s := by decide +kernel
private theorem row2475ok : ∀ s : OrbitMatrix.Shift, Good 2475 s := by decide +kernel
private theorem row2476ok : ∀ s : OrbitMatrix.Shift, Good 2476 s := by decide +kernel
private theorem row2477ok : ∀ s : OrbitMatrix.Shift, Good 2477 s := by decide +kernel
private theorem row2478ok : ∀ s : OrbitMatrix.Shift, Good 2478 s := by decide +kernel
private theorem row2479ok : ∀ s : OrbitMatrix.Shift, Good 2479 s := by decide +kernel
theorem check2464 : ∀ i, 2464 ≤ i → i < 2480 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2464ok) (singleton row2465ok)) (joinRanges (singleton row2466ok) (singleton row2467ok))) (joinRanges (joinRanges (singleton row2468ok) (singleton row2469ok)) (joinRanges (singleton row2470ok) (singleton row2471ok)))) (joinRanges (joinRanges (joinRanges (singleton row2472ok) (singleton row2473ok)) (joinRanges (singleton row2474ok) (singleton row2475ok))) (joinRanges (joinRanges (singleton row2476ok) (singleton row2477ok)) (joinRanges (singleton row2478ok) (singleton row2479ok)))))
end Folkman.Solution.RoundTwo.Record
