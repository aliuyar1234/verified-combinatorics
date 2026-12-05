import Folkman.Record.Checks.Check2448
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2544ok : ∀ s : OrbitMatrix.Shift, Good 2544 s := by decide +kernel
private theorem row2545ok : ∀ s : OrbitMatrix.Shift, Good 2545 s := by decide +kernel
private theorem row2546ok : ∀ s : OrbitMatrix.Shift, Good 2546 s := by decide +kernel
private theorem row2547ok : ∀ s : OrbitMatrix.Shift, Good 2547 s := by decide +kernel
private theorem row2548ok : ∀ s : OrbitMatrix.Shift, Good 2548 s := by decide +kernel
private theorem row2549ok : ∀ s : OrbitMatrix.Shift, Good 2549 s := by decide +kernel
private theorem row2550ok : ∀ s : OrbitMatrix.Shift, Good 2550 s := by decide +kernel
private theorem row2551ok : ∀ s : OrbitMatrix.Shift, Good 2551 s := by decide +kernel
private theorem row2552ok : ∀ s : OrbitMatrix.Shift, Good 2552 s := by decide +kernel
private theorem row2553ok : ∀ s : OrbitMatrix.Shift, Good 2553 s := by decide +kernel
private theorem row2554ok : ∀ s : OrbitMatrix.Shift, Good 2554 s := by decide +kernel
private theorem row2555ok : ∀ s : OrbitMatrix.Shift, Good 2555 s := by decide +kernel
private theorem row2556ok : ∀ s : OrbitMatrix.Shift, Good 2556 s := by decide +kernel
private theorem row2557ok : ∀ s : OrbitMatrix.Shift, Good 2557 s := by decide +kernel
private theorem row2558ok : ∀ s : OrbitMatrix.Shift, Good 2558 s := by decide +kernel
private theorem row2559ok : ∀ s : OrbitMatrix.Shift, Good 2559 s := by decide +kernel
theorem check2544 : ∀ i, 2544 ≤ i → i < 2560 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2544ok) (singleton row2545ok)) (joinRanges (singleton row2546ok) (singleton row2547ok))) (joinRanges (joinRanges (singleton row2548ok) (singleton row2549ok)) (joinRanges (singleton row2550ok) (singleton row2551ok)))) (joinRanges (joinRanges (joinRanges (singleton row2552ok) (singleton row2553ok)) (joinRanges (singleton row2554ok) (singleton row2555ok))) (joinRanges (joinRanges (singleton row2556ok) (singleton row2557ok)) (joinRanges (singleton row2558ok) (singleton row2559ok)))))
end Folkman.Solution.RoundTwo.Record
