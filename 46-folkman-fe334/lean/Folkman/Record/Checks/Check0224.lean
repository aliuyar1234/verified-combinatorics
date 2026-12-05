import Folkman.Record.Checks.Check0128
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row224ok : ∀ s : OrbitMatrix.Shift, Good 224 s := by decide +kernel
private theorem row225ok : ∀ s : OrbitMatrix.Shift, Good 225 s := by decide +kernel
private theorem row226ok : ∀ s : OrbitMatrix.Shift, Good 226 s := by decide +kernel
private theorem row227ok : ∀ s : OrbitMatrix.Shift, Good 227 s := by decide +kernel
private theorem row228ok : ∀ s : OrbitMatrix.Shift, Good 228 s := by decide +kernel
private theorem row229ok : ∀ s : OrbitMatrix.Shift, Good 229 s := by decide +kernel
private theorem row230ok : ∀ s : OrbitMatrix.Shift, Good 230 s := by decide +kernel
private theorem row231ok : ∀ s : OrbitMatrix.Shift, Good 231 s := by decide +kernel
private theorem row232ok : ∀ s : OrbitMatrix.Shift, Good 232 s := by decide +kernel
private theorem row233ok : ∀ s : OrbitMatrix.Shift, Good 233 s := by decide +kernel
private theorem row234ok : ∀ s : OrbitMatrix.Shift, Good 234 s := by decide +kernel
private theorem row235ok : ∀ s : OrbitMatrix.Shift, Good 235 s := by decide +kernel
private theorem row236ok : ∀ s : OrbitMatrix.Shift, Good 236 s := by decide +kernel
private theorem row237ok : ∀ s : OrbitMatrix.Shift, Good 237 s := by decide +kernel
private theorem row238ok : ∀ s : OrbitMatrix.Shift, Good 238 s := by decide +kernel
private theorem row239ok : ∀ s : OrbitMatrix.Shift, Good 239 s := by decide +kernel
theorem check224 : ∀ i, 224 ≤ i → i < 240 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row224ok) (singleton row225ok)) (joinRanges (singleton row226ok) (singleton row227ok))) (joinRanges (joinRanges (singleton row228ok) (singleton row229ok)) (joinRanges (singleton row230ok) (singleton row231ok)))) (joinRanges (joinRanges (joinRanges (singleton row232ok) (singleton row233ok)) (joinRanges (singleton row234ok) (singleton row235ok))) (joinRanges (joinRanges (singleton row236ok) (singleton row237ok)) (joinRanges (singleton row238ok) (singleton row239ok)))))
end Folkman.Solution.RoundTwo.Record
