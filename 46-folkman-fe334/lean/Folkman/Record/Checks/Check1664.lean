import Folkman.Record.Checks.Check1568
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1664ok : ∀ s : OrbitMatrix.Shift, Good 1664 s := by decide +kernel
private theorem row1665ok : ∀ s : OrbitMatrix.Shift, Good 1665 s := by decide +kernel
private theorem row1666ok : ∀ s : OrbitMatrix.Shift, Good 1666 s := by decide +kernel
private theorem row1667ok : ∀ s : OrbitMatrix.Shift, Good 1667 s := by decide +kernel
private theorem row1668ok : ∀ s : OrbitMatrix.Shift, Good 1668 s := by decide +kernel
private theorem row1669ok : ∀ s : OrbitMatrix.Shift, Good 1669 s := by decide +kernel
private theorem row1670ok : ∀ s : OrbitMatrix.Shift, Good 1670 s := by decide +kernel
private theorem row1671ok : ∀ s : OrbitMatrix.Shift, Good 1671 s := by decide +kernel
private theorem row1672ok : ∀ s : OrbitMatrix.Shift, Good 1672 s := by decide +kernel
private theorem row1673ok : ∀ s : OrbitMatrix.Shift, Good 1673 s := by decide +kernel
private theorem row1674ok : ∀ s : OrbitMatrix.Shift, Good 1674 s := by decide +kernel
private theorem row1675ok : ∀ s : OrbitMatrix.Shift, Good 1675 s := by decide +kernel
private theorem row1676ok : ∀ s : OrbitMatrix.Shift, Good 1676 s := by decide +kernel
private theorem row1677ok : ∀ s : OrbitMatrix.Shift, Good 1677 s := by decide +kernel
private theorem row1678ok : ∀ s : OrbitMatrix.Shift, Good 1678 s := by decide +kernel
private theorem row1679ok : ∀ s : OrbitMatrix.Shift, Good 1679 s := by decide +kernel
theorem check1664 : ∀ i, 1664 ≤ i → i < 1680 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1664ok) (singleton row1665ok)) (joinRanges (singleton row1666ok) (singleton row1667ok))) (joinRanges (joinRanges (singleton row1668ok) (singleton row1669ok)) (joinRanges (singleton row1670ok) (singleton row1671ok)))) (joinRanges (joinRanges (joinRanges (singleton row1672ok) (singleton row1673ok)) (joinRanges (singleton row1674ok) (singleton row1675ok))) (joinRanges (joinRanges (singleton row1676ok) (singleton row1677ok)) (joinRanges (singleton row1678ok) (singleton row1679ok)))))
end Folkman.Solution.RoundTwo.Record
