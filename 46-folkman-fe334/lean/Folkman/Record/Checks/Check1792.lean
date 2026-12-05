import Folkman.Record.Checks.Check1696
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1792ok : ∀ s : OrbitMatrix.Shift, Good 1792 s := by decide +kernel
private theorem row1793ok : ∀ s : OrbitMatrix.Shift, Good 1793 s := by decide +kernel
private theorem row1794ok : ∀ s : OrbitMatrix.Shift, Good 1794 s := by decide +kernel
private theorem row1795ok : ∀ s : OrbitMatrix.Shift, Good 1795 s := by decide +kernel
private theorem row1796ok : ∀ s : OrbitMatrix.Shift, Good 1796 s := by decide +kernel
private theorem row1797ok : ∀ s : OrbitMatrix.Shift, Good 1797 s := by decide +kernel
private theorem row1798ok : ∀ s : OrbitMatrix.Shift, Good 1798 s := by decide +kernel
private theorem row1799ok : ∀ s : OrbitMatrix.Shift, Good 1799 s := by decide +kernel
private theorem row1800ok : ∀ s : OrbitMatrix.Shift, Good 1800 s := by decide +kernel
private theorem row1801ok : ∀ s : OrbitMatrix.Shift, Good 1801 s := by decide +kernel
private theorem row1802ok : ∀ s : OrbitMatrix.Shift, Good 1802 s := by decide +kernel
private theorem row1803ok : ∀ s : OrbitMatrix.Shift, Good 1803 s := by decide +kernel
private theorem row1804ok : ∀ s : OrbitMatrix.Shift, Good 1804 s := by decide +kernel
private theorem row1805ok : ∀ s : OrbitMatrix.Shift, Good 1805 s := by decide +kernel
private theorem row1806ok : ∀ s : OrbitMatrix.Shift, Good 1806 s := by decide +kernel
private theorem row1807ok : ∀ s : OrbitMatrix.Shift, Good 1807 s := by decide +kernel
theorem check1792 : ∀ i, 1792 ≤ i → i < 1808 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1792ok) (singleton row1793ok)) (joinRanges (singleton row1794ok) (singleton row1795ok))) (joinRanges (joinRanges (singleton row1796ok) (singleton row1797ok)) (joinRanges (singleton row1798ok) (singleton row1799ok)))) (joinRanges (joinRanges (joinRanges (singleton row1800ok) (singleton row1801ok)) (joinRanges (singleton row1802ok) (singleton row1803ok))) (joinRanges (joinRanges (singleton row1804ok) (singleton row1805ok)) (joinRanges (singleton row1806ok) (singleton row1807ok)))))
end Folkman.Solution.RoundTwo.Record
