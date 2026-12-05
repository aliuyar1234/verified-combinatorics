import Folkman.Record.Checks.Check2480
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2576ok : ∀ s : OrbitMatrix.Shift, Good 2576 s := by decide +kernel
private theorem row2577ok : ∀ s : OrbitMatrix.Shift, Good 2577 s := by decide +kernel
private theorem row2578ok : ∀ s : OrbitMatrix.Shift, Good 2578 s := by decide +kernel
private theorem row2579ok : ∀ s : OrbitMatrix.Shift, Good 2579 s := by decide +kernel
private theorem row2580ok : ∀ s : OrbitMatrix.Shift, Good 2580 s := by decide +kernel
private theorem row2581ok : ∀ s : OrbitMatrix.Shift, Good 2581 s := by decide +kernel
private theorem row2582ok : ∀ s : OrbitMatrix.Shift, Good 2582 s := by decide +kernel
private theorem row2583ok : ∀ s : OrbitMatrix.Shift, Good 2583 s := by decide +kernel
private theorem row2584ok : ∀ s : OrbitMatrix.Shift, Good 2584 s := by decide +kernel
private theorem row2585ok : ∀ s : OrbitMatrix.Shift, Good 2585 s := by decide +kernel
private theorem row2586ok : ∀ s : OrbitMatrix.Shift, Good 2586 s := by decide +kernel
private theorem row2587ok : ∀ s : OrbitMatrix.Shift, Good 2587 s := by decide +kernel
private theorem row2588ok : ∀ s : OrbitMatrix.Shift, Good 2588 s := by decide +kernel
private theorem row2589ok : ∀ s : OrbitMatrix.Shift, Good 2589 s := by decide +kernel
private theorem row2590ok : ∀ s : OrbitMatrix.Shift, Good 2590 s := by decide +kernel
private theorem row2591ok : ∀ s : OrbitMatrix.Shift, Good 2591 s := by decide +kernel
theorem check2576 : ∀ i, 2576 ≤ i → i < 2592 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2576ok) (singleton row2577ok)) (joinRanges (singleton row2578ok) (singleton row2579ok))) (joinRanges (joinRanges (singleton row2580ok) (singleton row2581ok)) (joinRanges (singleton row2582ok) (singleton row2583ok)))) (joinRanges (joinRanges (joinRanges (singleton row2584ok) (singleton row2585ok)) (joinRanges (singleton row2586ok) (singleton row2587ok))) (joinRanges (joinRanges (singleton row2588ok) (singleton row2589ok)) (joinRanges (singleton row2590ok) (singleton row2591ok)))))
end Folkman.Solution.RoundTwo.Record
