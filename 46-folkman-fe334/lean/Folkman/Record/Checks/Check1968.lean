import Folkman.Record.Checks.Check1872
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1968ok : ∀ s : OrbitMatrix.Shift, Good 1968 s := by decide +kernel
private theorem row1969ok : ∀ s : OrbitMatrix.Shift, Good 1969 s := by decide +kernel
private theorem row1970ok : ∀ s : OrbitMatrix.Shift, Good 1970 s := by decide +kernel
private theorem row1971ok : ∀ s : OrbitMatrix.Shift, Good 1971 s := by decide +kernel
private theorem row1972ok : ∀ s : OrbitMatrix.Shift, Good 1972 s := by decide +kernel
private theorem row1973ok : ∀ s : OrbitMatrix.Shift, Good 1973 s := by decide +kernel
private theorem row1974ok : ∀ s : OrbitMatrix.Shift, Good 1974 s := by decide +kernel
private theorem row1975ok : ∀ s : OrbitMatrix.Shift, Good 1975 s := by decide +kernel
private theorem row1976ok : ∀ s : OrbitMatrix.Shift, Good 1976 s := by decide +kernel
private theorem row1977ok : ∀ s : OrbitMatrix.Shift, Good 1977 s := by decide +kernel
private theorem row1978ok : ∀ s : OrbitMatrix.Shift, Good 1978 s := by decide +kernel
private theorem row1979ok : ∀ s : OrbitMatrix.Shift, Good 1979 s := by decide +kernel
private theorem row1980ok : ∀ s : OrbitMatrix.Shift, Good 1980 s := by decide +kernel
private theorem row1981ok : ∀ s : OrbitMatrix.Shift, Good 1981 s := by decide +kernel
private theorem row1982ok : ∀ s : OrbitMatrix.Shift, Good 1982 s := by decide +kernel
private theorem row1983ok : ∀ s : OrbitMatrix.Shift, Good 1983 s := by decide +kernel
theorem check1968 : ∀ i, 1968 ≤ i → i < 1984 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1968ok) (singleton row1969ok)) (joinRanges (singleton row1970ok) (singleton row1971ok))) (joinRanges (joinRanges (singleton row1972ok) (singleton row1973ok)) (joinRanges (singleton row1974ok) (singleton row1975ok)))) (joinRanges (joinRanges (joinRanges (singleton row1976ok) (singleton row1977ok)) (joinRanges (singleton row1978ok) (singleton row1979ok))) (joinRanges (joinRanges (singleton row1980ok) (singleton row1981ok)) (joinRanges (singleton row1982ok) (singleton row1983ok)))))
end Folkman.Solution.RoundTwo.Record
