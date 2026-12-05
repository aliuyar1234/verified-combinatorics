import Folkman.Record.Checks.Check0192
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row288ok : ∀ s : OrbitMatrix.Shift, Good 288 s := by decide +kernel
private theorem row289ok : ∀ s : OrbitMatrix.Shift, Good 289 s := by decide +kernel
private theorem row290ok : ∀ s : OrbitMatrix.Shift, Good 290 s := by decide +kernel
private theorem row291ok : ∀ s : OrbitMatrix.Shift, Good 291 s := by decide +kernel
private theorem row292ok : ∀ s : OrbitMatrix.Shift, Good 292 s := by decide +kernel
private theorem row293ok : ∀ s : OrbitMatrix.Shift, Good 293 s := by decide +kernel
private theorem row294ok : ∀ s : OrbitMatrix.Shift, Good 294 s := by decide +kernel
private theorem row295ok : ∀ s : OrbitMatrix.Shift, Good 295 s := by decide +kernel
private theorem row296ok : ∀ s : OrbitMatrix.Shift, Good 296 s := by decide +kernel
private theorem row297ok : ∀ s : OrbitMatrix.Shift, Good 297 s := by decide +kernel
private theorem row298ok : ∀ s : OrbitMatrix.Shift, Good 298 s := by decide +kernel
private theorem row299ok : ∀ s : OrbitMatrix.Shift, Good 299 s := by decide +kernel
private theorem row300ok : ∀ s : OrbitMatrix.Shift, Good 300 s := by decide +kernel
private theorem row301ok : ∀ s : OrbitMatrix.Shift, Good 301 s := by decide +kernel
private theorem row302ok : ∀ s : OrbitMatrix.Shift, Good 302 s := by decide +kernel
private theorem row303ok : ∀ s : OrbitMatrix.Shift, Good 303 s := by decide +kernel
theorem check288 : ∀ i, 288 ≤ i → i < 304 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row288ok) (singleton row289ok)) (joinRanges (singleton row290ok) (singleton row291ok))) (joinRanges (joinRanges (singleton row292ok) (singleton row293ok)) (joinRanges (singleton row294ok) (singleton row295ok)))) (joinRanges (joinRanges (joinRanges (singleton row296ok) (singleton row297ok)) (joinRanges (singleton row298ok) (singleton row299ok))) (joinRanges (joinRanges (singleton row300ok) (singleton row301ok)) (joinRanges (singleton row302ok) (singleton row303ok)))))
end Folkman.Solution.RoundTwo.Record
