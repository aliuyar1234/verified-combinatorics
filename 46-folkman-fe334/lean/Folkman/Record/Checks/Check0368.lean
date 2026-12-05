import Folkman.Record.Checks.Check0272
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row368ok : ∀ s : OrbitMatrix.Shift, Good 368 s := by decide +kernel
private theorem row369ok : ∀ s : OrbitMatrix.Shift, Good 369 s := by decide +kernel
private theorem row370ok : ∀ s : OrbitMatrix.Shift, Good 370 s := by decide +kernel
private theorem row371ok : ∀ s : OrbitMatrix.Shift, Good 371 s := by decide +kernel
private theorem row372ok : ∀ s : OrbitMatrix.Shift, Good 372 s := by decide +kernel
private theorem row373ok : ∀ s : OrbitMatrix.Shift, Good 373 s := by decide +kernel
private theorem row374ok : ∀ s : OrbitMatrix.Shift, Good 374 s := by decide +kernel
private theorem row375ok : ∀ s : OrbitMatrix.Shift, Good 375 s := by decide +kernel
private theorem row376ok : ∀ s : OrbitMatrix.Shift, Good 376 s := by decide +kernel
private theorem row377ok : ∀ s : OrbitMatrix.Shift, Good 377 s := by decide +kernel
private theorem row378ok : ∀ s : OrbitMatrix.Shift, Good 378 s := by decide +kernel
private theorem row379ok : ∀ s : OrbitMatrix.Shift, Good 379 s := by decide +kernel
private theorem row380ok : ∀ s : OrbitMatrix.Shift, Good 380 s := by decide +kernel
private theorem row381ok : ∀ s : OrbitMatrix.Shift, Good 381 s := by decide +kernel
private theorem row382ok : ∀ s : OrbitMatrix.Shift, Good 382 s := by decide +kernel
private theorem row383ok : ∀ s : OrbitMatrix.Shift, Good 383 s := by decide +kernel
theorem check368 : ∀ i, 368 ≤ i → i < 384 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row368ok) (singleton row369ok)) (joinRanges (singleton row370ok) (singleton row371ok))) (joinRanges (joinRanges (singleton row372ok) (singleton row373ok)) (joinRanges (singleton row374ok) (singleton row375ok)))) (joinRanges (joinRanges (joinRanges (singleton row376ok) (singleton row377ok)) (joinRanges (singleton row378ok) (singleton row379ok))) (joinRanges (joinRanges (singleton row380ok) (singleton row381ok)) (joinRanges (singleton row382ok) (singleton row383ok)))))
end Folkman.Solution.RoundTwo.Record
