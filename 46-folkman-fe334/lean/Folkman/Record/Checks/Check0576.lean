import Folkman.Record.Checks.Check0480
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row576ok : ∀ s : OrbitMatrix.Shift, Good 576 s := by decide +kernel
private theorem row577ok : ∀ s : OrbitMatrix.Shift, Good 577 s := by decide +kernel
private theorem row578ok : ∀ s : OrbitMatrix.Shift, Good 578 s := by decide +kernel
private theorem row579ok : ∀ s : OrbitMatrix.Shift, Good 579 s := by decide +kernel
private theorem row580ok : ∀ s : OrbitMatrix.Shift, Good 580 s := by decide +kernel
private theorem row581ok : ∀ s : OrbitMatrix.Shift, Good 581 s := by decide +kernel
private theorem row582ok : ∀ s : OrbitMatrix.Shift, Good 582 s := by decide +kernel
private theorem row583ok : ∀ s : OrbitMatrix.Shift, Good 583 s := by decide +kernel
private theorem row584ok : ∀ s : OrbitMatrix.Shift, Good 584 s := by decide +kernel
private theorem row585ok : ∀ s : OrbitMatrix.Shift, Good 585 s := by decide +kernel
private theorem row586ok : ∀ s : OrbitMatrix.Shift, Good 586 s := by decide +kernel
private theorem row587ok : ∀ s : OrbitMatrix.Shift, Good 587 s := by decide +kernel
private theorem row588ok : ∀ s : OrbitMatrix.Shift, Good 588 s := by decide +kernel
private theorem row589ok : ∀ s : OrbitMatrix.Shift, Good 589 s := by decide +kernel
private theorem row590ok : ∀ s : OrbitMatrix.Shift, Good 590 s := by decide +kernel
private theorem row591ok : ∀ s : OrbitMatrix.Shift, Good 591 s := by decide +kernel
theorem check576 : ∀ i, 576 ≤ i → i < 592 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row576ok) (singleton row577ok)) (joinRanges (singleton row578ok) (singleton row579ok))) (joinRanges (joinRanges (singleton row580ok) (singleton row581ok)) (joinRanges (singleton row582ok) (singleton row583ok)))) (joinRanges (joinRanges (joinRanges (singleton row584ok) (singleton row585ok)) (joinRanges (singleton row586ok) (singleton row587ok))) (joinRanges (joinRanges (singleton row588ok) (singleton row589ok)) (joinRanges (singleton row590ok) (singleton row591ok)))))
end Folkman.Solution.RoundTwo.Record
