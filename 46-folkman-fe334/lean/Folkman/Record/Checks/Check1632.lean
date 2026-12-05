import Folkman.Record.Checks.Check1536
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1632ok : ∀ s : OrbitMatrix.Shift, Good 1632 s := by decide +kernel
private theorem row1633ok : ∀ s : OrbitMatrix.Shift, Good 1633 s := by decide +kernel
private theorem row1634ok : ∀ s : OrbitMatrix.Shift, Good 1634 s := by decide +kernel
private theorem row1635ok : ∀ s : OrbitMatrix.Shift, Good 1635 s := by decide +kernel
private theorem row1636ok : ∀ s : OrbitMatrix.Shift, Good 1636 s := by decide +kernel
private theorem row1637ok : ∀ s : OrbitMatrix.Shift, Good 1637 s := by decide +kernel
private theorem row1638ok : ∀ s : OrbitMatrix.Shift, Good 1638 s := by decide +kernel
private theorem row1639ok : ∀ s : OrbitMatrix.Shift, Good 1639 s := by decide +kernel
private theorem row1640ok : ∀ s : OrbitMatrix.Shift, Good 1640 s := by decide +kernel
private theorem row1641ok : ∀ s : OrbitMatrix.Shift, Good 1641 s := by decide +kernel
private theorem row1642ok : ∀ s : OrbitMatrix.Shift, Good 1642 s := by decide +kernel
private theorem row1643ok : ∀ s : OrbitMatrix.Shift, Good 1643 s := by decide +kernel
private theorem row1644ok : ∀ s : OrbitMatrix.Shift, Good 1644 s := by decide +kernel
private theorem row1645ok : ∀ s : OrbitMatrix.Shift, Good 1645 s := by decide +kernel
private theorem row1646ok : ∀ s : OrbitMatrix.Shift, Good 1646 s := by decide +kernel
private theorem row1647ok : ∀ s : OrbitMatrix.Shift, Good 1647 s := by decide +kernel
theorem check1632 : ∀ i, 1632 ≤ i → i < 1648 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1632ok) (singleton row1633ok)) (joinRanges (singleton row1634ok) (singleton row1635ok))) (joinRanges (joinRanges (singleton row1636ok) (singleton row1637ok)) (joinRanges (singleton row1638ok) (singleton row1639ok)))) (joinRanges (joinRanges (joinRanges (singleton row1640ok) (singleton row1641ok)) (joinRanges (singleton row1642ok) (singleton row1643ok))) (joinRanges (joinRanges (singleton row1644ok) (singleton row1645ok)) (joinRanges (singleton row1646ok) (singleton row1647ok)))))
end Folkman.Solution.RoundTwo.Record
