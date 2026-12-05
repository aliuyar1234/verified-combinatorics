import Folkman.Record.Checks.Check2464
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2560ok : ∀ s : OrbitMatrix.Shift, Good 2560 s := by decide +kernel
private theorem row2561ok : ∀ s : OrbitMatrix.Shift, Good 2561 s := by decide +kernel
private theorem row2562ok : ∀ s : OrbitMatrix.Shift, Good 2562 s := by decide +kernel
private theorem row2563ok : ∀ s : OrbitMatrix.Shift, Good 2563 s := by decide +kernel
private theorem row2564ok : ∀ s : OrbitMatrix.Shift, Good 2564 s := by decide +kernel
private theorem row2565ok : ∀ s : OrbitMatrix.Shift, Good 2565 s := by decide +kernel
private theorem row2566ok : ∀ s : OrbitMatrix.Shift, Good 2566 s := by decide +kernel
private theorem row2567ok : ∀ s : OrbitMatrix.Shift, Good 2567 s := by decide +kernel
private theorem row2568ok : ∀ s : OrbitMatrix.Shift, Good 2568 s := by decide +kernel
private theorem row2569ok : ∀ s : OrbitMatrix.Shift, Good 2569 s := by decide +kernel
private theorem row2570ok : ∀ s : OrbitMatrix.Shift, Good 2570 s := by decide +kernel
private theorem row2571ok : ∀ s : OrbitMatrix.Shift, Good 2571 s := by decide +kernel
private theorem row2572ok : ∀ s : OrbitMatrix.Shift, Good 2572 s := by decide +kernel
private theorem row2573ok : ∀ s : OrbitMatrix.Shift, Good 2573 s := by decide +kernel
private theorem row2574ok : ∀ s : OrbitMatrix.Shift, Good 2574 s := by decide +kernel
private theorem row2575ok : ∀ s : OrbitMatrix.Shift, Good 2575 s := by decide +kernel
theorem check2560 : ∀ i, 2560 ≤ i → i < 2576 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2560ok) (singleton row2561ok)) (joinRanges (singleton row2562ok) (singleton row2563ok))) (joinRanges (joinRanges (singleton row2564ok) (singleton row2565ok)) (joinRanges (singleton row2566ok) (singleton row2567ok)))) (joinRanges (joinRanges (joinRanges (singleton row2568ok) (singleton row2569ok)) (joinRanges (singleton row2570ok) (singleton row2571ok))) (joinRanges (joinRanges (singleton row2572ok) (singleton row2573ok)) (joinRanges (singleton row2574ok) (singleton row2575ok)))))
end Folkman.Solution.RoundTwo.Record
