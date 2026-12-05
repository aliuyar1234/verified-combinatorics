import Folkman.Record.Checks.Check1984
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2080ok : ∀ s : OrbitMatrix.Shift, Good 2080 s := by decide +kernel
private theorem row2081ok : ∀ s : OrbitMatrix.Shift, Good 2081 s := by decide +kernel
private theorem row2082ok : ∀ s : OrbitMatrix.Shift, Good 2082 s := by decide +kernel
private theorem row2083ok : ∀ s : OrbitMatrix.Shift, Good 2083 s := by decide +kernel
private theorem row2084ok : ∀ s : OrbitMatrix.Shift, Good 2084 s := by decide +kernel
private theorem row2085ok : ∀ s : OrbitMatrix.Shift, Good 2085 s := by decide +kernel
private theorem row2086ok : ∀ s : OrbitMatrix.Shift, Good 2086 s := by decide +kernel
private theorem row2087ok : ∀ s : OrbitMatrix.Shift, Good 2087 s := by decide +kernel
private theorem row2088ok : ∀ s : OrbitMatrix.Shift, Good 2088 s := by decide +kernel
private theorem row2089ok : ∀ s : OrbitMatrix.Shift, Good 2089 s := by decide +kernel
private theorem row2090ok : ∀ s : OrbitMatrix.Shift, Good 2090 s := by decide +kernel
private theorem row2091ok : ∀ s : OrbitMatrix.Shift, Good 2091 s := by decide +kernel
private theorem row2092ok : ∀ s : OrbitMatrix.Shift, Good 2092 s := by decide +kernel
private theorem row2093ok : ∀ s : OrbitMatrix.Shift, Good 2093 s := by decide +kernel
private theorem row2094ok : ∀ s : OrbitMatrix.Shift, Good 2094 s := by decide +kernel
private theorem row2095ok : ∀ s : OrbitMatrix.Shift, Good 2095 s := by decide +kernel
theorem check2080 : ∀ i, 2080 ≤ i → i < 2096 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2080ok) (singleton row2081ok)) (joinRanges (singleton row2082ok) (singleton row2083ok))) (joinRanges (joinRanges (singleton row2084ok) (singleton row2085ok)) (joinRanges (singleton row2086ok) (singleton row2087ok)))) (joinRanges (joinRanges (joinRanges (singleton row2088ok) (singleton row2089ok)) (joinRanges (singleton row2090ok) (singleton row2091ok))) (joinRanges (joinRanges (singleton row2092ok) (singleton row2093ok)) (joinRanges (singleton row2094ok) (singleton row2095ok)))))
end Folkman.Solution.RoundTwo.Record
