import Folkman.Record.Checks.Check1584
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1680ok : ∀ s : OrbitMatrix.Shift, Good 1680 s := by decide +kernel
private theorem row1681ok : ∀ s : OrbitMatrix.Shift, Good 1681 s := by decide +kernel
private theorem row1682ok : ∀ s : OrbitMatrix.Shift, Good 1682 s := by decide +kernel
private theorem row1683ok : ∀ s : OrbitMatrix.Shift, Good 1683 s := by decide +kernel
private theorem row1684ok : ∀ s : OrbitMatrix.Shift, Good 1684 s := by decide +kernel
private theorem row1685ok : ∀ s : OrbitMatrix.Shift, Good 1685 s := by decide +kernel
private theorem row1686ok : ∀ s : OrbitMatrix.Shift, Good 1686 s := by decide +kernel
private theorem row1687ok : ∀ s : OrbitMatrix.Shift, Good 1687 s := by decide +kernel
private theorem row1688ok : ∀ s : OrbitMatrix.Shift, Good 1688 s := by decide +kernel
private theorem row1689ok : ∀ s : OrbitMatrix.Shift, Good 1689 s := by decide +kernel
private theorem row1690ok : ∀ s : OrbitMatrix.Shift, Good 1690 s := by decide +kernel
private theorem row1691ok : ∀ s : OrbitMatrix.Shift, Good 1691 s := by decide +kernel
private theorem row1692ok : ∀ s : OrbitMatrix.Shift, Good 1692 s := by decide +kernel
private theorem row1693ok : ∀ s : OrbitMatrix.Shift, Good 1693 s := by decide +kernel
private theorem row1694ok : ∀ s : OrbitMatrix.Shift, Good 1694 s := by decide +kernel
private theorem row1695ok : ∀ s : OrbitMatrix.Shift, Good 1695 s := by decide +kernel
theorem check1680 : ∀ i, 1680 ≤ i → i < 1696 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1680ok) (singleton row1681ok)) (joinRanges (singleton row1682ok) (singleton row1683ok))) (joinRanges (joinRanges (singleton row1684ok) (singleton row1685ok)) (joinRanges (singleton row1686ok) (singleton row1687ok)))) (joinRanges (joinRanges (joinRanges (singleton row1688ok) (singleton row1689ok)) (joinRanges (singleton row1690ok) (singleton row1691ok))) (joinRanges (joinRanges (singleton row1692ok) (singleton row1693ok)) (joinRanges (singleton row1694ok) (singleton row1695ok)))))
end Folkman.Solution.RoundTwo.Record
