import Folkman.Record.Checks.Check2416
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2512ok : ∀ s : OrbitMatrix.Shift, Good 2512 s := by decide +kernel
private theorem row2513ok : ∀ s : OrbitMatrix.Shift, Good 2513 s := by decide +kernel
private theorem row2514ok : ∀ s : OrbitMatrix.Shift, Good 2514 s := by decide +kernel
private theorem row2515ok : ∀ s : OrbitMatrix.Shift, Good 2515 s := by decide +kernel
private theorem row2516ok : ∀ s : OrbitMatrix.Shift, Good 2516 s := by decide +kernel
private theorem row2517ok : ∀ s : OrbitMatrix.Shift, Good 2517 s := by decide +kernel
private theorem row2518ok : ∀ s : OrbitMatrix.Shift, Good 2518 s := by decide +kernel
private theorem row2519ok : ∀ s : OrbitMatrix.Shift, Good 2519 s := by decide +kernel
private theorem row2520ok : ∀ s : OrbitMatrix.Shift, Good 2520 s := by decide +kernel
private theorem row2521ok : ∀ s : OrbitMatrix.Shift, Good 2521 s := by decide +kernel
private theorem row2522ok : ∀ s : OrbitMatrix.Shift, Good 2522 s := by decide +kernel
private theorem row2523ok : ∀ s : OrbitMatrix.Shift, Good 2523 s := by decide +kernel
private theorem row2524ok : ∀ s : OrbitMatrix.Shift, Good 2524 s := by decide +kernel
private theorem row2525ok : ∀ s : OrbitMatrix.Shift, Good 2525 s := by decide +kernel
private theorem row2526ok : ∀ s : OrbitMatrix.Shift, Good 2526 s := by decide +kernel
private theorem row2527ok : ∀ s : OrbitMatrix.Shift, Good 2527 s := by decide +kernel
theorem check2512 : ∀ i, 2512 ≤ i → i < 2528 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2512ok) (singleton row2513ok)) (joinRanges (singleton row2514ok) (singleton row2515ok))) (joinRanges (joinRanges (singleton row2516ok) (singleton row2517ok)) (joinRanges (singleton row2518ok) (singleton row2519ok)))) (joinRanges (joinRanges (joinRanges (singleton row2520ok) (singleton row2521ok)) (joinRanges (singleton row2522ok) (singleton row2523ok))) (joinRanges (joinRanges (singleton row2524ok) (singleton row2525ok)) (joinRanges (singleton row2526ok) (singleton row2527ok)))))
end Folkman.Solution.RoundTwo.Record
