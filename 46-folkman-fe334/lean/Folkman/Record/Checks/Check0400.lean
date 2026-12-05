import Folkman.Record.Checks.Check0304
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row400ok : ∀ s : OrbitMatrix.Shift, Good 400 s := by decide +kernel
private theorem row401ok : ∀ s : OrbitMatrix.Shift, Good 401 s := by decide +kernel
private theorem row402ok : ∀ s : OrbitMatrix.Shift, Good 402 s := by decide +kernel
private theorem row403ok : ∀ s : OrbitMatrix.Shift, Good 403 s := by decide +kernel
private theorem row404ok : ∀ s : OrbitMatrix.Shift, Good 404 s := by decide +kernel
private theorem row405ok : ∀ s : OrbitMatrix.Shift, Good 405 s := by decide +kernel
private theorem row406ok : ∀ s : OrbitMatrix.Shift, Good 406 s := by decide +kernel
private theorem row407ok : ∀ s : OrbitMatrix.Shift, Good 407 s := by decide +kernel
private theorem row408ok : ∀ s : OrbitMatrix.Shift, Good 408 s := by decide +kernel
private theorem row409ok : ∀ s : OrbitMatrix.Shift, Good 409 s := by decide +kernel
private theorem row410ok : ∀ s : OrbitMatrix.Shift, Good 410 s := by decide +kernel
private theorem row411ok : ∀ s : OrbitMatrix.Shift, Good 411 s := by decide +kernel
private theorem row412ok : ∀ s : OrbitMatrix.Shift, Good 412 s := by decide +kernel
private theorem row413ok : ∀ s : OrbitMatrix.Shift, Good 413 s := by decide +kernel
private theorem row414ok : ∀ s : OrbitMatrix.Shift, Good 414 s := by decide +kernel
private theorem row415ok : ∀ s : OrbitMatrix.Shift, Good 415 s := by decide +kernel
theorem check400 : ∀ i, 400 ≤ i → i < 416 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row400ok) (singleton row401ok)) (joinRanges (singleton row402ok) (singleton row403ok))) (joinRanges (joinRanges (singleton row404ok) (singleton row405ok)) (joinRanges (singleton row406ok) (singleton row407ok)))) (joinRanges (joinRanges (joinRanges (singleton row408ok) (singleton row409ok)) (joinRanges (singleton row410ok) (singleton row411ok))) (joinRanges (joinRanges (singleton row412ok) (singleton row413ok)) (joinRanges (singleton row414ok) (singleton row415ok)))))
end Folkman.Solution.RoundTwo.Record
