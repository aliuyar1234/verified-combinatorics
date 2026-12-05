import Folkman.Record.Checks.Check1552
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1648ok : ∀ s : OrbitMatrix.Shift, Good 1648 s := by decide +kernel
private theorem row1649ok : ∀ s : OrbitMatrix.Shift, Good 1649 s := by decide +kernel
private theorem row1650ok : ∀ s : OrbitMatrix.Shift, Good 1650 s := by decide +kernel
private theorem row1651ok : ∀ s : OrbitMatrix.Shift, Good 1651 s := by decide +kernel
private theorem row1652ok : ∀ s : OrbitMatrix.Shift, Good 1652 s := by decide +kernel
private theorem row1653ok : ∀ s : OrbitMatrix.Shift, Good 1653 s := by decide +kernel
private theorem row1654ok : ∀ s : OrbitMatrix.Shift, Good 1654 s := by decide +kernel
private theorem row1655ok : ∀ s : OrbitMatrix.Shift, Good 1655 s := by decide +kernel
private theorem row1656ok : ∀ s : OrbitMatrix.Shift, Good 1656 s := by decide +kernel
private theorem row1657ok : ∀ s : OrbitMatrix.Shift, Good 1657 s := by decide +kernel
private theorem row1658ok : ∀ s : OrbitMatrix.Shift, Good 1658 s := by decide +kernel
private theorem row1659ok : ∀ s : OrbitMatrix.Shift, Good 1659 s := by decide +kernel
private theorem row1660ok : ∀ s : OrbitMatrix.Shift, Good 1660 s := by decide +kernel
private theorem row1661ok : ∀ s : OrbitMatrix.Shift, Good 1661 s := by decide +kernel
private theorem row1662ok : ∀ s : OrbitMatrix.Shift, Good 1662 s := by decide +kernel
private theorem row1663ok : ∀ s : OrbitMatrix.Shift, Good 1663 s := by decide +kernel
theorem check1648 : ∀ i, 1648 ≤ i → i < 1664 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1648ok) (singleton row1649ok)) (joinRanges (singleton row1650ok) (singleton row1651ok))) (joinRanges (joinRanges (singleton row1652ok) (singleton row1653ok)) (joinRanges (singleton row1654ok) (singleton row1655ok)))) (joinRanges (joinRanges (joinRanges (singleton row1656ok) (singleton row1657ok)) (joinRanges (singleton row1658ok) (singleton row1659ok))) (joinRanges (joinRanges (singleton row1660ok) (singleton row1661ok)) (joinRanges (singleton row1662ok) (singleton row1663ok)))))
end Folkman.Solution.RoundTwo.Record
