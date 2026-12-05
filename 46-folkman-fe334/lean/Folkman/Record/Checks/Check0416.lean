import Folkman.Record.Checks.Check0320
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row416ok : ∀ s : OrbitMatrix.Shift, Good 416 s := by decide +kernel
private theorem row417ok : ∀ s : OrbitMatrix.Shift, Good 417 s := by decide +kernel
private theorem row418ok : ∀ s : OrbitMatrix.Shift, Good 418 s := by decide +kernel
private theorem row419ok : ∀ s : OrbitMatrix.Shift, Good 419 s := by decide +kernel
private theorem row420ok : ∀ s : OrbitMatrix.Shift, Good 420 s := by decide +kernel
private theorem row421ok : ∀ s : OrbitMatrix.Shift, Good 421 s := by decide +kernel
private theorem row422ok : ∀ s : OrbitMatrix.Shift, Good 422 s := by decide +kernel
private theorem row423ok : ∀ s : OrbitMatrix.Shift, Good 423 s := by decide +kernel
private theorem row424ok : ∀ s : OrbitMatrix.Shift, Good 424 s := by decide +kernel
private theorem row425ok : ∀ s : OrbitMatrix.Shift, Good 425 s := by decide +kernel
private theorem row426ok : ∀ s : OrbitMatrix.Shift, Good 426 s := by decide +kernel
private theorem row427ok : ∀ s : OrbitMatrix.Shift, Good 427 s := by decide +kernel
private theorem row428ok : ∀ s : OrbitMatrix.Shift, Good 428 s := by decide +kernel
private theorem row429ok : ∀ s : OrbitMatrix.Shift, Good 429 s := by decide +kernel
private theorem row430ok : ∀ s : OrbitMatrix.Shift, Good 430 s := by decide +kernel
private theorem row431ok : ∀ s : OrbitMatrix.Shift, Good 431 s := by decide +kernel
theorem check416 : ∀ i, 416 ≤ i → i < 432 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row416ok) (singleton row417ok)) (joinRanges (singleton row418ok) (singleton row419ok))) (joinRanges (joinRanges (singleton row420ok) (singleton row421ok)) (joinRanges (singleton row422ok) (singleton row423ok)))) (joinRanges (joinRanges (joinRanges (singleton row424ok) (singleton row425ok)) (joinRanges (singleton row426ok) (singleton row427ok))) (joinRanges (joinRanges (singleton row428ok) (singleton row429ok)) (joinRanges (singleton row430ok) (singleton row431ok)))))
end Folkman.Solution.RoundTwo.Record
