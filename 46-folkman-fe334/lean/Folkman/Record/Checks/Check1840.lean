import Folkman.Record.Checks.Check1744
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1840ok : ∀ s : OrbitMatrix.Shift, Good 1840 s := by decide +kernel
private theorem row1841ok : ∀ s : OrbitMatrix.Shift, Good 1841 s := by decide +kernel
private theorem row1842ok : ∀ s : OrbitMatrix.Shift, Good 1842 s := by decide +kernel
private theorem row1843ok : ∀ s : OrbitMatrix.Shift, Good 1843 s := by decide +kernel
private theorem row1844ok : ∀ s : OrbitMatrix.Shift, Good 1844 s := by decide +kernel
private theorem row1845ok : ∀ s : OrbitMatrix.Shift, Good 1845 s := by decide +kernel
private theorem row1846ok : ∀ s : OrbitMatrix.Shift, Good 1846 s := by decide +kernel
private theorem row1847ok : ∀ s : OrbitMatrix.Shift, Good 1847 s := by decide +kernel
private theorem row1848ok : ∀ s : OrbitMatrix.Shift, Good 1848 s := by decide +kernel
private theorem row1849ok : ∀ s : OrbitMatrix.Shift, Good 1849 s := by decide +kernel
private theorem row1850ok : ∀ s : OrbitMatrix.Shift, Good 1850 s := by decide +kernel
private theorem row1851ok : ∀ s : OrbitMatrix.Shift, Good 1851 s := by decide +kernel
private theorem row1852ok : ∀ s : OrbitMatrix.Shift, Good 1852 s := by decide +kernel
private theorem row1853ok : ∀ s : OrbitMatrix.Shift, Good 1853 s := by decide +kernel
private theorem row1854ok : ∀ s : OrbitMatrix.Shift, Good 1854 s := by decide +kernel
private theorem row1855ok : ∀ s : OrbitMatrix.Shift, Good 1855 s := by decide +kernel
theorem check1840 : ∀ i, 1840 ≤ i → i < 1856 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1840ok) (singleton row1841ok)) (joinRanges (singleton row1842ok) (singleton row1843ok))) (joinRanges (joinRanges (singleton row1844ok) (singleton row1845ok)) (joinRanges (singleton row1846ok) (singleton row1847ok)))) (joinRanges (joinRanges (joinRanges (singleton row1848ok) (singleton row1849ok)) (joinRanges (singleton row1850ok) (singleton row1851ok))) (joinRanges (joinRanges (singleton row1852ok) (singleton row1853ok)) (joinRanges (singleton row1854ok) (singleton row1855ok)))))
end Folkman.Solution.RoundTwo.Record
