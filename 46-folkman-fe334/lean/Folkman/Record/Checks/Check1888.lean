import Folkman.Record.Checks.Check1792
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1888ok : ∀ s : OrbitMatrix.Shift, Good 1888 s := by decide +kernel
private theorem row1889ok : ∀ s : OrbitMatrix.Shift, Good 1889 s := by decide +kernel
private theorem row1890ok : ∀ s : OrbitMatrix.Shift, Good 1890 s := by decide +kernel
private theorem row1891ok : ∀ s : OrbitMatrix.Shift, Good 1891 s := by decide +kernel
private theorem row1892ok : ∀ s : OrbitMatrix.Shift, Good 1892 s := by decide +kernel
private theorem row1893ok : ∀ s : OrbitMatrix.Shift, Good 1893 s := by decide +kernel
private theorem row1894ok : ∀ s : OrbitMatrix.Shift, Good 1894 s := by decide +kernel
private theorem row1895ok : ∀ s : OrbitMatrix.Shift, Good 1895 s := by decide +kernel
private theorem row1896ok : ∀ s : OrbitMatrix.Shift, Good 1896 s := by decide +kernel
private theorem row1897ok : ∀ s : OrbitMatrix.Shift, Good 1897 s := by decide +kernel
private theorem row1898ok : ∀ s : OrbitMatrix.Shift, Good 1898 s := by decide +kernel
private theorem row1899ok : ∀ s : OrbitMatrix.Shift, Good 1899 s := by decide +kernel
private theorem row1900ok : ∀ s : OrbitMatrix.Shift, Good 1900 s := by decide +kernel
private theorem row1901ok : ∀ s : OrbitMatrix.Shift, Good 1901 s := by decide +kernel
private theorem row1902ok : ∀ s : OrbitMatrix.Shift, Good 1902 s := by decide +kernel
private theorem row1903ok : ∀ s : OrbitMatrix.Shift, Good 1903 s := by decide +kernel
theorem check1888 : ∀ i, 1888 ≤ i → i < 1904 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1888ok) (singleton row1889ok)) (joinRanges (singleton row1890ok) (singleton row1891ok))) (joinRanges (joinRanges (singleton row1892ok) (singleton row1893ok)) (joinRanges (singleton row1894ok) (singleton row1895ok)))) (joinRanges (joinRanges (joinRanges (singleton row1896ok) (singleton row1897ok)) (joinRanges (singleton row1898ok) (singleton row1899ok))) (joinRanges (joinRanges (singleton row1900ok) (singleton row1901ok)) (joinRanges (singleton row1902ok) (singleton row1903ok)))))
end Folkman.Solution.RoundTwo.Record
