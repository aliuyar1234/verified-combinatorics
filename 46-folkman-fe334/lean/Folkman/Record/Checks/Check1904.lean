import Folkman.Record.Checks.Check1808
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1904ok : ∀ s : OrbitMatrix.Shift, Good 1904 s := by decide +kernel
private theorem row1905ok : ∀ s : OrbitMatrix.Shift, Good 1905 s := by decide +kernel
private theorem row1906ok : ∀ s : OrbitMatrix.Shift, Good 1906 s := by decide +kernel
private theorem row1907ok : ∀ s : OrbitMatrix.Shift, Good 1907 s := by decide +kernel
private theorem row1908ok : ∀ s : OrbitMatrix.Shift, Good 1908 s := by decide +kernel
private theorem row1909ok : ∀ s : OrbitMatrix.Shift, Good 1909 s := by decide +kernel
private theorem row1910ok : ∀ s : OrbitMatrix.Shift, Good 1910 s := by decide +kernel
private theorem row1911ok : ∀ s : OrbitMatrix.Shift, Good 1911 s := by decide +kernel
private theorem row1912ok : ∀ s : OrbitMatrix.Shift, Good 1912 s := by decide +kernel
private theorem row1913ok : ∀ s : OrbitMatrix.Shift, Good 1913 s := by decide +kernel
private theorem row1914ok : ∀ s : OrbitMatrix.Shift, Good 1914 s := by decide +kernel
private theorem row1915ok : ∀ s : OrbitMatrix.Shift, Good 1915 s := by decide +kernel
private theorem row1916ok : ∀ s : OrbitMatrix.Shift, Good 1916 s := by decide +kernel
private theorem row1917ok : ∀ s : OrbitMatrix.Shift, Good 1917 s := by decide +kernel
private theorem row1918ok : ∀ s : OrbitMatrix.Shift, Good 1918 s := by decide +kernel
private theorem row1919ok : ∀ s : OrbitMatrix.Shift, Good 1919 s := by decide +kernel
theorem check1904 : ∀ i, 1904 ≤ i → i < 1920 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1904ok) (singleton row1905ok)) (joinRanges (singleton row1906ok) (singleton row1907ok))) (joinRanges (joinRanges (singleton row1908ok) (singleton row1909ok)) (joinRanges (singleton row1910ok) (singleton row1911ok)))) (joinRanges (joinRanges (joinRanges (singleton row1912ok) (singleton row1913ok)) (joinRanges (singleton row1914ok) (singleton row1915ok))) (joinRanges (joinRanges (singleton row1916ok) (singleton row1917ok)) (joinRanges (singleton row1918ok) (singleton row1919ok)))))
end Folkman.Solution.RoundTwo.Record
