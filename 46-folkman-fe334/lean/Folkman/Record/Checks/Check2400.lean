import Folkman.Record.Checks.Check2304
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2400ok : ∀ s : OrbitMatrix.Shift, Good 2400 s := by decide +kernel
private theorem row2401ok : ∀ s : OrbitMatrix.Shift, Good 2401 s := by decide +kernel
private theorem row2402ok : ∀ s : OrbitMatrix.Shift, Good 2402 s := by decide +kernel
private theorem row2403ok : ∀ s : OrbitMatrix.Shift, Good 2403 s := by decide +kernel
private theorem row2404ok : ∀ s : OrbitMatrix.Shift, Good 2404 s := by decide +kernel
private theorem row2405ok : ∀ s : OrbitMatrix.Shift, Good 2405 s := by decide +kernel
private theorem row2406ok : ∀ s : OrbitMatrix.Shift, Good 2406 s := by decide +kernel
private theorem row2407ok : ∀ s : OrbitMatrix.Shift, Good 2407 s := by decide +kernel
private theorem row2408ok : ∀ s : OrbitMatrix.Shift, Good 2408 s := by decide +kernel
private theorem row2409ok : ∀ s : OrbitMatrix.Shift, Good 2409 s := by decide +kernel
private theorem row2410ok : ∀ s : OrbitMatrix.Shift, Good 2410 s := by decide +kernel
private theorem row2411ok : ∀ s : OrbitMatrix.Shift, Good 2411 s := by decide +kernel
private theorem row2412ok : ∀ s : OrbitMatrix.Shift, Good 2412 s := by decide +kernel
private theorem row2413ok : ∀ s : OrbitMatrix.Shift, Good 2413 s := by decide +kernel
private theorem row2414ok : ∀ s : OrbitMatrix.Shift, Good 2414 s := by decide +kernel
private theorem row2415ok : ∀ s : OrbitMatrix.Shift, Good 2415 s := by decide +kernel
theorem check2400 : ∀ i, 2400 ≤ i → i < 2416 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2400ok) (singleton row2401ok)) (joinRanges (singleton row2402ok) (singleton row2403ok))) (joinRanges (joinRanges (singleton row2404ok) (singleton row2405ok)) (joinRanges (singleton row2406ok) (singleton row2407ok)))) (joinRanges (joinRanges (joinRanges (singleton row2408ok) (singleton row2409ok)) (joinRanges (singleton row2410ok) (singleton row2411ok))) (joinRanges (joinRanges (singleton row2412ok) (singleton row2413ok)) (joinRanges (singleton row2414ok) (singleton row2415ok)))))
end Folkman.Solution.RoundTwo.Record
