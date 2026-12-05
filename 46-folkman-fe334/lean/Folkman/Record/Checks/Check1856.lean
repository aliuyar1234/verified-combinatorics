import Folkman.Record.Checks.Check1760
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1856ok : ∀ s : OrbitMatrix.Shift, Good 1856 s := by decide +kernel
private theorem row1857ok : ∀ s : OrbitMatrix.Shift, Good 1857 s := by decide +kernel
private theorem row1858ok : ∀ s : OrbitMatrix.Shift, Good 1858 s := by decide +kernel
private theorem row1859ok : ∀ s : OrbitMatrix.Shift, Good 1859 s := by decide +kernel
private theorem row1860ok : ∀ s : OrbitMatrix.Shift, Good 1860 s := by decide +kernel
private theorem row1861ok : ∀ s : OrbitMatrix.Shift, Good 1861 s := by decide +kernel
private theorem row1862ok : ∀ s : OrbitMatrix.Shift, Good 1862 s := by decide +kernel
private theorem row1863ok : ∀ s : OrbitMatrix.Shift, Good 1863 s := by decide +kernel
private theorem row1864ok : ∀ s : OrbitMatrix.Shift, Good 1864 s := by decide +kernel
private theorem row1865ok : ∀ s : OrbitMatrix.Shift, Good 1865 s := by decide +kernel
private theorem row1866ok : ∀ s : OrbitMatrix.Shift, Good 1866 s := by decide +kernel
private theorem row1867ok : ∀ s : OrbitMatrix.Shift, Good 1867 s := by decide +kernel
private theorem row1868ok : ∀ s : OrbitMatrix.Shift, Good 1868 s := by decide +kernel
private theorem row1869ok : ∀ s : OrbitMatrix.Shift, Good 1869 s := by decide +kernel
private theorem row1870ok : ∀ s : OrbitMatrix.Shift, Good 1870 s := by decide +kernel
private theorem row1871ok : ∀ s : OrbitMatrix.Shift, Good 1871 s := by decide +kernel
theorem check1856 : ∀ i, 1856 ≤ i → i < 1872 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1856ok) (singleton row1857ok)) (joinRanges (singleton row1858ok) (singleton row1859ok))) (joinRanges (joinRanges (singleton row1860ok) (singleton row1861ok)) (joinRanges (singleton row1862ok) (singleton row1863ok)))) (joinRanges (joinRanges (joinRanges (singleton row1864ok) (singleton row1865ok)) (joinRanges (singleton row1866ok) (singleton row1867ok))) (joinRanges (joinRanges (singleton row1868ok) (singleton row1869ok)) (joinRanges (singleton row1870ok) (singleton row1871ok)))))
end Folkman.Solution.RoundTwo.Record
