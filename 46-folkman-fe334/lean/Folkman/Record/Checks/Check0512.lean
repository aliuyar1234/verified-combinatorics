import Folkman.Record.Checks.Check0416
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row512ok : ∀ s : OrbitMatrix.Shift, Good 512 s := by decide +kernel
private theorem row513ok : ∀ s : OrbitMatrix.Shift, Good 513 s := by decide +kernel
private theorem row514ok : ∀ s : OrbitMatrix.Shift, Good 514 s := by decide +kernel
private theorem row515ok : ∀ s : OrbitMatrix.Shift, Good 515 s := by decide +kernel
private theorem row516ok : ∀ s : OrbitMatrix.Shift, Good 516 s := by decide +kernel
private theorem row517ok : ∀ s : OrbitMatrix.Shift, Good 517 s := by decide +kernel
private theorem row518ok : ∀ s : OrbitMatrix.Shift, Good 518 s := by decide +kernel
private theorem row519ok : ∀ s : OrbitMatrix.Shift, Good 519 s := by decide +kernel
private theorem row520ok : ∀ s : OrbitMatrix.Shift, Good 520 s := by decide +kernel
private theorem row521ok : ∀ s : OrbitMatrix.Shift, Good 521 s := by decide +kernel
private theorem row522ok : ∀ s : OrbitMatrix.Shift, Good 522 s := by decide +kernel
private theorem row523ok : ∀ s : OrbitMatrix.Shift, Good 523 s := by decide +kernel
private theorem row524ok : ∀ s : OrbitMatrix.Shift, Good 524 s := by decide +kernel
private theorem row525ok : ∀ s : OrbitMatrix.Shift, Good 525 s := by decide +kernel
private theorem row526ok : ∀ s : OrbitMatrix.Shift, Good 526 s := by decide +kernel
private theorem row527ok : ∀ s : OrbitMatrix.Shift, Good 527 s := by decide +kernel
theorem check512 : ∀ i, 512 ≤ i → i < 528 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row512ok) (singleton row513ok)) (joinRanges (singleton row514ok) (singleton row515ok))) (joinRanges (joinRanges (singleton row516ok) (singleton row517ok)) (joinRanges (singleton row518ok) (singleton row519ok)))) (joinRanges (joinRanges (joinRanges (singleton row520ok) (singleton row521ok)) (joinRanges (singleton row522ok) (singleton row523ok))) (joinRanges (joinRanges (singleton row524ok) (singleton row525ok)) (joinRanges (singleton row526ok) (singleton row527ok)))))
end Folkman.Solution.RoundTwo.Record
