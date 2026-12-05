import Folkman.Record.Checks.Check2352
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2448ok : ∀ s : OrbitMatrix.Shift, Good 2448 s := by decide +kernel
private theorem row2449ok : ∀ s : OrbitMatrix.Shift, Good 2449 s := by decide +kernel
private theorem row2450ok : ∀ s : OrbitMatrix.Shift, Good 2450 s := by decide +kernel
private theorem row2451ok : ∀ s : OrbitMatrix.Shift, Good 2451 s := by decide +kernel
private theorem row2452ok : ∀ s : OrbitMatrix.Shift, Good 2452 s := by decide +kernel
private theorem row2453ok : ∀ s : OrbitMatrix.Shift, Good 2453 s := by decide +kernel
private theorem row2454ok : ∀ s : OrbitMatrix.Shift, Good 2454 s := by decide +kernel
private theorem row2455ok : ∀ s : OrbitMatrix.Shift, Good 2455 s := by decide +kernel
private theorem row2456ok : ∀ s : OrbitMatrix.Shift, Good 2456 s := by decide +kernel
private theorem row2457ok : ∀ s : OrbitMatrix.Shift, Good 2457 s := by decide +kernel
private theorem row2458ok : ∀ s : OrbitMatrix.Shift, Good 2458 s := by decide +kernel
private theorem row2459ok : ∀ s : OrbitMatrix.Shift, Good 2459 s := by decide +kernel
private theorem row2460ok : ∀ s : OrbitMatrix.Shift, Good 2460 s := by decide +kernel
private theorem row2461ok : ∀ s : OrbitMatrix.Shift, Good 2461 s := by decide +kernel
private theorem row2462ok : ∀ s : OrbitMatrix.Shift, Good 2462 s := by decide +kernel
private theorem row2463ok : ∀ s : OrbitMatrix.Shift, Good 2463 s := by decide +kernel
theorem check2448 : ∀ i, 2448 ≤ i → i < 2464 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2448ok) (singleton row2449ok)) (joinRanges (singleton row2450ok) (singleton row2451ok))) (joinRanges (joinRanges (singleton row2452ok) (singleton row2453ok)) (joinRanges (singleton row2454ok) (singleton row2455ok)))) (joinRanges (joinRanges (joinRanges (singleton row2456ok) (singleton row2457ok)) (joinRanges (singleton row2458ok) (singleton row2459ok))) (joinRanges (joinRanges (singleton row2460ok) (singleton row2461ok)) (joinRanges (singleton row2462ok) (singleton row2463ok)))))
end Folkman.Solution.RoundTwo.Record
