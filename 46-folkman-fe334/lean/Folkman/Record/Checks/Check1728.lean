import Folkman.Record.Checks.Check1632
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1728ok : ∀ s : OrbitMatrix.Shift, Good 1728 s := by decide +kernel
private theorem row1729ok : ∀ s : OrbitMatrix.Shift, Good 1729 s := by decide +kernel
private theorem row1730ok : ∀ s : OrbitMatrix.Shift, Good 1730 s := by decide +kernel
private theorem row1731ok : ∀ s : OrbitMatrix.Shift, Good 1731 s := by decide +kernel
private theorem row1732ok : ∀ s : OrbitMatrix.Shift, Good 1732 s := by decide +kernel
private theorem row1733ok : ∀ s : OrbitMatrix.Shift, Good 1733 s := by decide +kernel
private theorem row1734ok : ∀ s : OrbitMatrix.Shift, Good 1734 s := by decide +kernel
private theorem row1735ok : ∀ s : OrbitMatrix.Shift, Good 1735 s := by decide +kernel
private theorem row1736ok : ∀ s : OrbitMatrix.Shift, Good 1736 s := by decide +kernel
private theorem row1737ok : ∀ s : OrbitMatrix.Shift, Good 1737 s := by decide +kernel
private theorem row1738ok : ∀ s : OrbitMatrix.Shift, Good 1738 s := by decide +kernel
private theorem row1739ok : ∀ s : OrbitMatrix.Shift, Good 1739 s := by decide +kernel
private theorem row1740ok : ∀ s : OrbitMatrix.Shift, Good 1740 s := by decide +kernel
private theorem row1741ok : ∀ s : OrbitMatrix.Shift, Good 1741 s := by decide +kernel
private theorem row1742ok : ∀ s : OrbitMatrix.Shift, Good 1742 s := by decide +kernel
private theorem row1743ok : ∀ s : OrbitMatrix.Shift, Good 1743 s := by decide +kernel
theorem check1728 : ∀ i, 1728 ≤ i → i < 1744 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1728ok) (singleton row1729ok)) (joinRanges (singleton row1730ok) (singleton row1731ok))) (joinRanges (joinRanges (singleton row1732ok) (singleton row1733ok)) (joinRanges (singleton row1734ok) (singleton row1735ok)))) (joinRanges (joinRanges (joinRanges (singleton row1736ok) (singleton row1737ok)) (joinRanges (singleton row1738ok) (singleton row1739ok))) (joinRanges (joinRanges (singleton row1740ok) (singleton row1741ok)) (joinRanges (singleton row1742ok) (singleton row1743ok)))))
end Folkman.Solution.RoundTwo.Record
