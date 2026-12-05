import Folkman.Record.Checks.Check1712
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1808ok : ∀ s : OrbitMatrix.Shift, Good 1808 s := by decide +kernel
private theorem row1809ok : ∀ s : OrbitMatrix.Shift, Good 1809 s := by decide +kernel
private theorem row1810ok : ∀ s : OrbitMatrix.Shift, Good 1810 s := by decide +kernel
private theorem row1811ok : ∀ s : OrbitMatrix.Shift, Good 1811 s := by decide +kernel
private theorem row1812ok : ∀ s : OrbitMatrix.Shift, Good 1812 s := by decide +kernel
private theorem row1813ok : ∀ s : OrbitMatrix.Shift, Good 1813 s := by decide +kernel
private theorem row1814ok : ∀ s : OrbitMatrix.Shift, Good 1814 s := by decide +kernel
private theorem row1815ok : ∀ s : OrbitMatrix.Shift, Good 1815 s := by decide +kernel
private theorem row1816ok : ∀ s : OrbitMatrix.Shift, Good 1816 s := by decide +kernel
private theorem row1817ok : ∀ s : OrbitMatrix.Shift, Good 1817 s := by decide +kernel
private theorem row1818ok : ∀ s : OrbitMatrix.Shift, Good 1818 s := by decide +kernel
private theorem row1819ok : ∀ s : OrbitMatrix.Shift, Good 1819 s := by decide +kernel
private theorem row1820ok : ∀ s : OrbitMatrix.Shift, Good 1820 s := by decide +kernel
private theorem row1821ok : ∀ s : OrbitMatrix.Shift, Good 1821 s := by decide +kernel
private theorem row1822ok : ∀ s : OrbitMatrix.Shift, Good 1822 s := by decide +kernel
private theorem row1823ok : ∀ s : OrbitMatrix.Shift, Good 1823 s := by decide +kernel
theorem check1808 : ∀ i, 1808 ≤ i → i < 1824 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1808ok) (singleton row1809ok)) (joinRanges (singleton row1810ok) (singleton row1811ok))) (joinRanges (joinRanges (singleton row1812ok) (singleton row1813ok)) (joinRanges (singleton row1814ok) (singleton row1815ok)))) (joinRanges (joinRanges (joinRanges (singleton row1816ok) (singleton row1817ok)) (joinRanges (singleton row1818ok) (singleton row1819ok))) (joinRanges (joinRanges (singleton row1820ok) (singleton row1821ok)) (joinRanges (singleton row1822ok) (singleton row1823ok)))))
end Folkman.Solution.RoundTwo.Record
