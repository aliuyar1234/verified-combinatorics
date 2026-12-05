import Folkman.Record.Checks.Check1776
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1872ok : ∀ s : OrbitMatrix.Shift, Good 1872 s := by decide +kernel
private theorem row1873ok : ∀ s : OrbitMatrix.Shift, Good 1873 s := by decide +kernel
private theorem row1874ok : ∀ s : OrbitMatrix.Shift, Good 1874 s := by decide +kernel
private theorem row1875ok : ∀ s : OrbitMatrix.Shift, Good 1875 s := by decide +kernel
private theorem row1876ok : ∀ s : OrbitMatrix.Shift, Good 1876 s := by decide +kernel
private theorem row1877ok : ∀ s : OrbitMatrix.Shift, Good 1877 s := by decide +kernel
private theorem row1878ok : ∀ s : OrbitMatrix.Shift, Good 1878 s := by decide +kernel
private theorem row1879ok : ∀ s : OrbitMatrix.Shift, Good 1879 s := by decide +kernel
private theorem row1880ok : ∀ s : OrbitMatrix.Shift, Good 1880 s := by decide +kernel
private theorem row1881ok : ∀ s : OrbitMatrix.Shift, Good 1881 s := by decide +kernel
private theorem row1882ok : ∀ s : OrbitMatrix.Shift, Good 1882 s := by decide +kernel
private theorem row1883ok : ∀ s : OrbitMatrix.Shift, Good 1883 s := by decide +kernel
private theorem row1884ok : ∀ s : OrbitMatrix.Shift, Good 1884 s := by decide +kernel
private theorem row1885ok : ∀ s : OrbitMatrix.Shift, Good 1885 s := by decide +kernel
private theorem row1886ok : ∀ s : OrbitMatrix.Shift, Good 1886 s := by decide +kernel
private theorem row1887ok : ∀ s : OrbitMatrix.Shift, Good 1887 s := by decide +kernel
theorem check1872 : ∀ i, 1872 ≤ i → i < 1888 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1872ok) (singleton row1873ok)) (joinRanges (singleton row1874ok) (singleton row1875ok))) (joinRanges (joinRanges (singleton row1876ok) (singleton row1877ok)) (joinRanges (singleton row1878ok) (singleton row1879ok)))) (joinRanges (joinRanges (joinRanges (singleton row1880ok) (singleton row1881ok)) (joinRanges (singleton row1882ok) (singleton row1883ok))) (joinRanges (joinRanges (singleton row1884ok) (singleton row1885ok)) (joinRanges (singleton row1886ok) (singleton row1887ok)))))
end Folkman.Solution.RoundTwo.Record
