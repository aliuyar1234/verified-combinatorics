import Folkman.Record.Checks.Check0288
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row384ok : ∀ s : OrbitMatrix.Shift, Good 384 s := by decide +kernel
private theorem row385ok : ∀ s : OrbitMatrix.Shift, Good 385 s := by decide +kernel
private theorem row386ok : ∀ s : OrbitMatrix.Shift, Good 386 s := by decide +kernel
private theorem row387ok : ∀ s : OrbitMatrix.Shift, Good 387 s := by decide +kernel
private theorem row388ok : ∀ s : OrbitMatrix.Shift, Good 388 s := by decide +kernel
private theorem row389ok : ∀ s : OrbitMatrix.Shift, Good 389 s := by decide +kernel
private theorem row390ok : ∀ s : OrbitMatrix.Shift, Good 390 s := by decide +kernel
private theorem row391ok : ∀ s : OrbitMatrix.Shift, Good 391 s := by decide +kernel
private theorem row392ok : ∀ s : OrbitMatrix.Shift, Good 392 s := by decide +kernel
private theorem row393ok : ∀ s : OrbitMatrix.Shift, Good 393 s := by decide +kernel
private theorem row394ok : ∀ s : OrbitMatrix.Shift, Good 394 s := by decide +kernel
private theorem row395ok : ∀ s : OrbitMatrix.Shift, Good 395 s := by decide +kernel
private theorem row396ok : ∀ s : OrbitMatrix.Shift, Good 396 s := by decide +kernel
private theorem row397ok : ∀ s : OrbitMatrix.Shift, Good 397 s := by decide +kernel
private theorem row398ok : ∀ s : OrbitMatrix.Shift, Good 398 s := by decide +kernel
private theorem row399ok : ∀ s : OrbitMatrix.Shift, Good 399 s := by decide +kernel
theorem check384 : ∀ i, 384 ≤ i → i < 400 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row384ok) (singleton row385ok)) (joinRanges (singleton row386ok) (singleton row387ok))) (joinRanges (joinRanges (singleton row388ok) (singleton row389ok)) (joinRanges (singleton row390ok) (singleton row391ok)))) (joinRanges (joinRanges (joinRanges (singleton row392ok) (singleton row393ok)) (joinRanges (singleton row394ok) (singleton row395ok))) (joinRanges (joinRanges (singleton row396ok) (singleton row397ok)) (joinRanges (singleton row398ok) (singleton row399ok)))))
end Folkman.Solution.RoundTwo.Record
