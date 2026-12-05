import Folkman.Record.Checks.Check0496
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row592ok : ∀ s : OrbitMatrix.Shift, Good 592 s := by decide +kernel
private theorem row593ok : ∀ s : OrbitMatrix.Shift, Good 593 s := by decide +kernel
private theorem row594ok : ∀ s : OrbitMatrix.Shift, Good 594 s := by decide +kernel
private theorem row595ok : ∀ s : OrbitMatrix.Shift, Good 595 s := by decide +kernel
private theorem row596ok : ∀ s : OrbitMatrix.Shift, Good 596 s := by decide +kernel
private theorem row597ok : ∀ s : OrbitMatrix.Shift, Good 597 s := by decide +kernel
private theorem row598ok : ∀ s : OrbitMatrix.Shift, Good 598 s := by decide +kernel
private theorem row599ok : ∀ s : OrbitMatrix.Shift, Good 599 s := by decide +kernel
private theorem row600ok : ∀ s : OrbitMatrix.Shift, Good 600 s := by decide +kernel
private theorem row601ok : ∀ s : OrbitMatrix.Shift, Good 601 s := by decide +kernel
private theorem row602ok : ∀ s : OrbitMatrix.Shift, Good 602 s := by decide +kernel
private theorem row603ok : ∀ s : OrbitMatrix.Shift, Good 603 s := by decide +kernel
private theorem row604ok : ∀ s : OrbitMatrix.Shift, Good 604 s := by decide +kernel
private theorem row605ok : ∀ s : OrbitMatrix.Shift, Good 605 s := by decide +kernel
private theorem row606ok : ∀ s : OrbitMatrix.Shift, Good 606 s := by decide +kernel
private theorem row607ok : ∀ s : OrbitMatrix.Shift, Good 607 s := by decide +kernel
theorem check592 : ∀ i, 592 ≤ i → i < 608 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row592ok) (singleton row593ok)) (joinRanges (singleton row594ok) (singleton row595ok))) (joinRanges (joinRanges (singleton row596ok) (singleton row597ok)) (joinRanges (singleton row598ok) (singleton row599ok)))) (joinRanges (joinRanges (joinRanges (singleton row600ok) (singleton row601ok)) (joinRanges (singleton row602ok) (singleton row603ok))) (joinRanges (joinRanges (singleton row604ok) (singleton row605ok)) (joinRanges (singleton row606ok) (singleton row607ok)))))
end Folkman.Solution.RoundTwo.Record
