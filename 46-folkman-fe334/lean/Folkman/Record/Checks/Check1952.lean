import Folkman.Record.Checks.Check1856
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1952ok : ∀ s : OrbitMatrix.Shift, Good 1952 s := by decide +kernel
private theorem row1953ok : ∀ s : OrbitMatrix.Shift, Good 1953 s := by decide +kernel
private theorem row1954ok : ∀ s : OrbitMatrix.Shift, Good 1954 s := by decide +kernel
private theorem row1955ok : ∀ s : OrbitMatrix.Shift, Good 1955 s := by decide +kernel
private theorem row1956ok : ∀ s : OrbitMatrix.Shift, Good 1956 s := by decide +kernel
private theorem row1957ok : ∀ s : OrbitMatrix.Shift, Good 1957 s := by decide +kernel
private theorem row1958ok : ∀ s : OrbitMatrix.Shift, Good 1958 s := by decide +kernel
private theorem row1959ok : ∀ s : OrbitMatrix.Shift, Good 1959 s := by decide +kernel
private theorem row1960ok : ∀ s : OrbitMatrix.Shift, Good 1960 s := by decide +kernel
private theorem row1961ok : ∀ s : OrbitMatrix.Shift, Good 1961 s := by decide +kernel
private theorem row1962ok : ∀ s : OrbitMatrix.Shift, Good 1962 s := by decide +kernel
private theorem row1963ok : ∀ s : OrbitMatrix.Shift, Good 1963 s := by decide +kernel
private theorem row1964ok : ∀ s : OrbitMatrix.Shift, Good 1964 s := by decide +kernel
private theorem row1965ok : ∀ s : OrbitMatrix.Shift, Good 1965 s := by decide +kernel
private theorem row1966ok : ∀ s : OrbitMatrix.Shift, Good 1966 s := by decide +kernel
private theorem row1967ok : ∀ s : OrbitMatrix.Shift, Good 1967 s := by decide +kernel
theorem check1952 : ∀ i, 1952 ≤ i → i < 1968 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1952ok) (singleton row1953ok)) (joinRanges (singleton row1954ok) (singleton row1955ok))) (joinRanges (joinRanges (singleton row1956ok) (singleton row1957ok)) (joinRanges (singleton row1958ok) (singleton row1959ok)))) (joinRanges (joinRanges (joinRanges (singleton row1960ok) (singleton row1961ok)) (joinRanges (singleton row1962ok) (singleton row1963ok))) (joinRanges (joinRanges (singleton row1964ok) (singleton row1965ok)) (joinRanges (singleton row1966ok) (singleton row1967ok)))))
end Folkman.Solution.RoundTwo.Record
