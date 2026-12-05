import Folkman.Record.Checks.Check1936
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2032ok : ∀ s : OrbitMatrix.Shift, Good 2032 s := by decide +kernel
private theorem row2033ok : ∀ s : OrbitMatrix.Shift, Good 2033 s := by decide +kernel
private theorem row2034ok : ∀ s : OrbitMatrix.Shift, Good 2034 s := by decide +kernel
private theorem row2035ok : ∀ s : OrbitMatrix.Shift, Good 2035 s := by decide +kernel
private theorem row2036ok : ∀ s : OrbitMatrix.Shift, Good 2036 s := by decide +kernel
private theorem row2037ok : ∀ s : OrbitMatrix.Shift, Good 2037 s := by decide +kernel
private theorem row2038ok : ∀ s : OrbitMatrix.Shift, Good 2038 s := by decide +kernel
private theorem row2039ok : ∀ s : OrbitMatrix.Shift, Good 2039 s := by decide +kernel
private theorem row2040ok : ∀ s : OrbitMatrix.Shift, Good 2040 s := by decide +kernel
private theorem row2041ok : ∀ s : OrbitMatrix.Shift, Good 2041 s := by decide +kernel
private theorem row2042ok : ∀ s : OrbitMatrix.Shift, Good 2042 s := by decide +kernel
private theorem row2043ok : ∀ s : OrbitMatrix.Shift, Good 2043 s := by decide +kernel
private theorem row2044ok : ∀ s : OrbitMatrix.Shift, Good 2044 s := by decide +kernel
private theorem row2045ok : ∀ s : OrbitMatrix.Shift, Good 2045 s := by decide +kernel
private theorem row2046ok : ∀ s : OrbitMatrix.Shift, Good 2046 s := by decide +kernel
private theorem row2047ok : ∀ s : OrbitMatrix.Shift, Good 2047 s := by decide +kernel
theorem check2032 : ∀ i, 2032 ≤ i → i < 2048 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2032ok) (singleton row2033ok)) (joinRanges (singleton row2034ok) (singleton row2035ok))) (joinRanges (joinRanges (singleton row2036ok) (singleton row2037ok)) (joinRanges (singleton row2038ok) (singleton row2039ok)))) (joinRanges (joinRanges (joinRanges (singleton row2040ok) (singleton row2041ok)) (joinRanges (singleton row2042ok) (singleton row2043ok))) (joinRanges (joinRanges (singleton row2044ok) (singleton row2045ok)) (joinRanges (singleton row2046ok) (singleton row2047ok)))))
end Folkman.Solution.RoundTwo.Record
