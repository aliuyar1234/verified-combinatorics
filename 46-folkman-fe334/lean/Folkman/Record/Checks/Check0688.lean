import Folkman.Record.Checks.Check0592
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row688ok : ∀ s : OrbitMatrix.Shift, Good 688 s := by decide +kernel
private theorem row689ok : ∀ s : OrbitMatrix.Shift, Good 689 s := by decide +kernel
private theorem row690ok : ∀ s : OrbitMatrix.Shift, Good 690 s := by decide +kernel
private theorem row691ok : ∀ s : OrbitMatrix.Shift, Good 691 s := by decide +kernel
private theorem row692ok : ∀ s : OrbitMatrix.Shift, Good 692 s := by decide +kernel
private theorem row693ok : ∀ s : OrbitMatrix.Shift, Good 693 s := by decide +kernel
private theorem row694ok : ∀ s : OrbitMatrix.Shift, Good 694 s := by decide +kernel
private theorem row695ok : ∀ s : OrbitMatrix.Shift, Good 695 s := by decide +kernel
private theorem row696ok : ∀ s : OrbitMatrix.Shift, Good 696 s := by decide +kernel
private theorem row697ok : ∀ s : OrbitMatrix.Shift, Good 697 s := by decide +kernel
private theorem row698ok : ∀ s : OrbitMatrix.Shift, Good 698 s := by decide +kernel
private theorem row699ok : ∀ s : OrbitMatrix.Shift, Good 699 s := by decide +kernel
private theorem row700ok : ∀ s : OrbitMatrix.Shift, Good 700 s := by decide +kernel
private theorem row701ok : ∀ s : OrbitMatrix.Shift, Good 701 s := by decide +kernel
private theorem row702ok : ∀ s : OrbitMatrix.Shift, Good 702 s := by decide +kernel
private theorem row703ok : ∀ s : OrbitMatrix.Shift, Good 703 s := by decide +kernel
theorem check688 : ∀ i, 688 ≤ i → i < 704 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row688ok) (singleton row689ok)) (joinRanges (singleton row690ok) (singleton row691ok))) (joinRanges (joinRanges (singleton row692ok) (singleton row693ok)) (joinRanges (singleton row694ok) (singleton row695ok)))) (joinRanges (joinRanges (joinRanges (singleton row696ok) (singleton row697ok)) (joinRanges (singleton row698ok) (singleton row699ok))) (joinRanges (joinRanges (singleton row700ok) (singleton row701ok)) (joinRanges (singleton row702ok) (singleton row703ok)))))
end Folkman.Solution.RoundTwo.Record
