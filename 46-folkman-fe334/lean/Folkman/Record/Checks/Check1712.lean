import Folkman.Record.Checks.Check1616
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1712ok : ∀ s : OrbitMatrix.Shift, Good 1712 s := by decide +kernel
private theorem row1713ok : ∀ s : OrbitMatrix.Shift, Good 1713 s := by decide +kernel
private theorem row1714ok : ∀ s : OrbitMatrix.Shift, Good 1714 s := by decide +kernel
private theorem row1715ok : ∀ s : OrbitMatrix.Shift, Good 1715 s := by decide +kernel
private theorem row1716ok : ∀ s : OrbitMatrix.Shift, Good 1716 s := by decide +kernel
private theorem row1717ok : ∀ s : OrbitMatrix.Shift, Good 1717 s := by decide +kernel
private theorem row1718ok : ∀ s : OrbitMatrix.Shift, Good 1718 s := by decide +kernel
private theorem row1719ok : ∀ s : OrbitMatrix.Shift, Good 1719 s := by decide +kernel
private theorem row1720ok : ∀ s : OrbitMatrix.Shift, Good 1720 s := by decide +kernel
private theorem row1721ok : ∀ s : OrbitMatrix.Shift, Good 1721 s := by decide +kernel
private theorem row1722ok : ∀ s : OrbitMatrix.Shift, Good 1722 s := by decide +kernel
private theorem row1723ok : ∀ s : OrbitMatrix.Shift, Good 1723 s := by decide +kernel
private theorem row1724ok : ∀ s : OrbitMatrix.Shift, Good 1724 s := by decide +kernel
private theorem row1725ok : ∀ s : OrbitMatrix.Shift, Good 1725 s := by decide +kernel
private theorem row1726ok : ∀ s : OrbitMatrix.Shift, Good 1726 s := by decide +kernel
private theorem row1727ok : ∀ s : OrbitMatrix.Shift, Good 1727 s := by decide +kernel
theorem check1712 : ∀ i, 1712 ≤ i → i < 1728 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1712ok) (singleton row1713ok)) (joinRanges (singleton row1714ok) (singleton row1715ok))) (joinRanges (joinRanges (singleton row1716ok) (singleton row1717ok)) (joinRanges (singleton row1718ok) (singleton row1719ok)))) (joinRanges (joinRanges (joinRanges (singleton row1720ok) (singleton row1721ok)) (joinRanges (singleton row1722ok) (singleton row1723ok))) (joinRanges (joinRanges (singleton row1724ok) (singleton row1725ok)) (joinRanges (singleton row1726ok) (singleton row1727ok)))))
end Folkman.Solution.RoundTwo.Record
