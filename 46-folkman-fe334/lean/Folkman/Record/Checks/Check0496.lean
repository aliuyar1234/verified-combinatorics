import Folkman.Record.Checks.Check0400
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row496ok : ∀ s : OrbitMatrix.Shift, Good 496 s := by decide +kernel
private theorem row497ok : ∀ s : OrbitMatrix.Shift, Good 497 s := by decide +kernel
private theorem row498ok : ∀ s : OrbitMatrix.Shift, Good 498 s := by decide +kernel
private theorem row499ok : ∀ s : OrbitMatrix.Shift, Good 499 s := by decide +kernel
private theorem row500ok : ∀ s : OrbitMatrix.Shift, Good 500 s := by decide +kernel
private theorem row501ok : ∀ s : OrbitMatrix.Shift, Good 501 s := by decide +kernel
private theorem row502ok : ∀ s : OrbitMatrix.Shift, Good 502 s := by decide +kernel
private theorem row503ok : ∀ s : OrbitMatrix.Shift, Good 503 s := by decide +kernel
private theorem row504ok : ∀ s : OrbitMatrix.Shift, Good 504 s := by decide +kernel
private theorem row505ok : ∀ s : OrbitMatrix.Shift, Good 505 s := by decide +kernel
private theorem row506ok : ∀ s : OrbitMatrix.Shift, Good 506 s := by decide +kernel
private theorem row507ok : ∀ s : OrbitMatrix.Shift, Good 507 s := by decide +kernel
private theorem row508ok : ∀ s : OrbitMatrix.Shift, Good 508 s := by decide +kernel
private theorem row509ok : ∀ s : OrbitMatrix.Shift, Good 509 s := by decide +kernel
private theorem row510ok : ∀ s : OrbitMatrix.Shift, Good 510 s := by decide +kernel
private theorem row511ok : ∀ s : OrbitMatrix.Shift, Good 511 s := by decide +kernel
theorem check496 : ∀ i, 496 ≤ i → i < 512 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row496ok) (singleton row497ok)) (joinRanges (singleton row498ok) (singleton row499ok))) (joinRanges (joinRanges (singleton row500ok) (singleton row501ok)) (joinRanges (singleton row502ok) (singleton row503ok)))) (joinRanges (joinRanges (joinRanges (singleton row504ok) (singleton row505ok)) (joinRanges (singleton row506ok) (singleton row507ok))) (joinRanges (joinRanges (singleton row508ok) (singleton row509ok)) (joinRanges (singleton row510ok) (singleton row511ok)))))
end Folkman.Solution.RoundTwo.Record
