import Folkman.Record.Checks.Check2496
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2592ok : ∀ s : OrbitMatrix.Shift, Good 2592 s := by decide +kernel
private theorem row2593ok : ∀ s : OrbitMatrix.Shift, Good 2593 s := by decide +kernel
private theorem row2594ok : ∀ s : OrbitMatrix.Shift, Good 2594 s := by decide +kernel
private theorem row2595ok : ∀ s : OrbitMatrix.Shift, Good 2595 s := by decide +kernel
private theorem row2596ok : ∀ s : OrbitMatrix.Shift, Good 2596 s := by decide +kernel
private theorem row2597ok : ∀ s : OrbitMatrix.Shift, Good 2597 s := by decide +kernel
private theorem row2598ok : ∀ s : OrbitMatrix.Shift, Good 2598 s := by decide +kernel
private theorem row2599ok : ∀ s : OrbitMatrix.Shift, Good 2599 s := by decide +kernel
private theorem row2600ok : ∀ s : OrbitMatrix.Shift, Good 2600 s := by decide +kernel
private theorem row2601ok : ∀ s : OrbitMatrix.Shift, Good 2601 s := by decide +kernel
private theorem row2602ok : ∀ s : OrbitMatrix.Shift, Good 2602 s := by decide +kernel
private theorem row2603ok : ∀ s : OrbitMatrix.Shift, Good 2603 s := by decide +kernel
private theorem row2604ok : ∀ s : OrbitMatrix.Shift, Good 2604 s := by decide +kernel
private theorem row2605ok : ∀ s : OrbitMatrix.Shift, Good 2605 s := by decide +kernel
private theorem row2606ok : ∀ s : OrbitMatrix.Shift, Good 2606 s := by decide +kernel
private theorem row2607ok : ∀ s : OrbitMatrix.Shift, Good 2607 s := by decide +kernel
theorem check2592 : ∀ i, 2592 ≤ i → i < 2608 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2592ok) (singleton row2593ok)) (joinRanges (singleton row2594ok) (singleton row2595ok))) (joinRanges (joinRanges (singleton row2596ok) (singleton row2597ok)) (joinRanges (singleton row2598ok) (singleton row2599ok)))) (joinRanges (joinRanges (joinRanges (singleton row2600ok) (singleton row2601ok)) (joinRanges (singleton row2602ok) (singleton row2603ok))) (joinRanges (joinRanges (singleton row2604ok) (singleton row2605ok)) (joinRanges (singleton row2606ok) (singleton row2607ok)))))
end Folkman.Solution.RoundTwo.Record
