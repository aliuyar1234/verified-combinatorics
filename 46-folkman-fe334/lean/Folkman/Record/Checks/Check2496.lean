import Folkman.Record.Checks.Check2400
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2496ok : ∀ s : OrbitMatrix.Shift, Good 2496 s := by decide +kernel
private theorem row2497ok : ∀ s : OrbitMatrix.Shift, Good 2497 s := by decide +kernel
private theorem row2498ok : ∀ s : OrbitMatrix.Shift, Good 2498 s := by decide +kernel
private theorem row2499ok : ∀ s : OrbitMatrix.Shift, Good 2499 s := by decide +kernel
private theorem row2500ok : ∀ s : OrbitMatrix.Shift, Good 2500 s := by decide +kernel
private theorem row2501ok : ∀ s : OrbitMatrix.Shift, Good 2501 s := by decide +kernel
private theorem row2502ok : ∀ s : OrbitMatrix.Shift, Good 2502 s := by decide +kernel
private theorem row2503ok : ∀ s : OrbitMatrix.Shift, Good 2503 s := by decide +kernel
private theorem row2504ok : ∀ s : OrbitMatrix.Shift, Good 2504 s := by decide +kernel
private theorem row2505ok : ∀ s : OrbitMatrix.Shift, Good 2505 s := by decide +kernel
private theorem row2506ok : ∀ s : OrbitMatrix.Shift, Good 2506 s := by decide +kernel
private theorem row2507ok : ∀ s : OrbitMatrix.Shift, Good 2507 s := by decide +kernel
private theorem row2508ok : ∀ s : OrbitMatrix.Shift, Good 2508 s := by decide +kernel
private theorem row2509ok : ∀ s : OrbitMatrix.Shift, Good 2509 s := by decide +kernel
private theorem row2510ok : ∀ s : OrbitMatrix.Shift, Good 2510 s := by decide +kernel
private theorem row2511ok : ∀ s : OrbitMatrix.Shift, Good 2511 s := by decide +kernel
theorem check2496 : ∀ i, 2496 ≤ i → i < 2512 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2496ok) (singleton row2497ok)) (joinRanges (singleton row2498ok) (singleton row2499ok))) (joinRanges (joinRanges (singleton row2500ok) (singleton row2501ok)) (joinRanges (singleton row2502ok) (singleton row2503ok)))) (joinRanges (joinRanges (joinRanges (singleton row2504ok) (singleton row2505ok)) (joinRanges (singleton row2506ok) (singleton row2507ok))) (joinRanges (joinRanges (singleton row2508ok) (singleton row2509ok)) (joinRanges (singleton row2510ok) (singleton row2511ok)))))
end Folkman.Solution.RoundTwo.Record
