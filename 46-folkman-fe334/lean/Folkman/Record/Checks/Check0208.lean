import Folkman.Record.Checks.Check0112
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row208ok : ∀ s : OrbitMatrix.Shift, Good 208 s := by decide +kernel
private theorem row209ok : ∀ s : OrbitMatrix.Shift, Good 209 s := by decide +kernel
private theorem row210ok : ∀ s : OrbitMatrix.Shift, Good 210 s := by decide +kernel
private theorem row211ok : ∀ s : OrbitMatrix.Shift, Good 211 s := by decide +kernel
private theorem row212ok : ∀ s : OrbitMatrix.Shift, Good 212 s := by decide +kernel
private theorem row213ok : ∀ s : OrbitMatrix.Shift, Good 213 s := by decide +kernel
private theorem row214ok : ∀ s : OrbitMatrix.Shift, Good 214 s := by decide +kernel
private theorem row215ok : ∀ s : OrbitMatrix.Shift, Good 215 s := by decide +kernel
private theorem row216ok : ∀ s : OrbitMatrix.Shift, Good 216 s := by decide +kernel
private theorem row217ok : ∀ s : OrbitMatrix.Shift, Good 217 s := by decide +kernel
private theorem row218ok : ∀ s : OrbitMatrix.Shift, Good 218 s := by decide +kernel
private theorem row219ok : ∀ s : OrbitMatrix.Shift, Good 219 s := by decide +kernel
private theorem row220ok : ∀ s : OrbitMatrix.Shift, Good 220 s := by decide +kernel
private theorem row221ok : ∀ s : OrbitMatrix.Shift, Good 221 s := by decide +kernel
private theorem row222ok : ∀ s : OrbitMatrix.Shift, Good 222 s := by decide +kernel
private theorem row223ok : ∀ s : OrbitMatrix.Shift, Good 223 s := by decide +kernel
theorem check208 : ∀ i, 208 ≤ i → i < 224 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row208ok) (singleton row209ok)) (joinRanges (singleton row210ok) (singleton row211ok))) (joinRanges (joinRanges (singleton row212ok) (singleton row213ok)) (joinRanges (singleton row214ok) (singleton row215ok)))) (joinRanges (joinRanges (joinRanges (singleton row216ok) (singleton row217ok)) (joinRanges (singleton row218ok) (singleton row219ok))) (joinRanges (joinRanges (singleton row220ok) (singleton row221ok)) (joinRanges (singleton row222ok) (singleton row223ok)))))
end Folkman.Solution.RoundTwo.Record
