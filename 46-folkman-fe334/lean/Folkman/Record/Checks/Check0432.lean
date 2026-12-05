import Folkman.Record.Checks.Check0336
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row432ok : ∀ s : OrbitMatrix.Shift, Good 432 s := by decide +kernel
private theorem row433ok : ∀ s : OrbitMatrix.Shift, Good 433 s := by decide +kernel
private theorem row434ok : ∀ s : OrbitMatrix.Shift, Good 434 s := by decide +kernel
private theorem row435ok : ∀ s : OrbitMatrix.Shift, Good 435 s := by decide +kernel
private theorem row436ok : ∀ s : OrbitMatrix.Shift, Good 436 s := by decide +kernel
private theorem row437ok : ∀ s : OrbitMatrix.Shift, Good 437 s := by decide +kernel
private theorem row438ok : ∀ s : OrbitMatrix.Shift, Good 438 s := by decide +kernel
private theorem row439ok : ∀ s : OrbitMatrix.Shift, Good 439 s := by decide +kernel
private theorem row440ok : ∀ s : OrbitMatrix.Shift, Good 440 s := by decide +kernel
private theorem row441ok : ∀ s : OrbitMatrix.Shift, Good 441 s := by decide +kernel
private theorem row442ok : ∀ s : OrbitMatrix.Shift, Good 442 s := by decide +kernel
private theorem row443ok : ∀ s : OrbitMatrix.Shift, Good 443 s := by decide +kernel
private theorem row444ok : ∀ s : OrbitMatrix.Shift, Good 444 s := by decide +kernel
private theorem row445ok : ∀ s : OrbitMatrix.Shift, Good 445 s := by decide +kernel
private theorem row446ok : ∀ s : OrbitMatrix.Shift, Good 446 s := by decide +kernel
private theorem row447ok : ∀ s : OrbitMatrix.Shift, Good 447 s := by decide +kernel
theorem check432 : ∀ i, 432 ≤ i → i < 448 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row432ok) (singleton row433ok)) (joinRanges (singleton row434ok) (singleton row435ok))) (joinRanges (joinRanges (singleton row436ok) (singleton row437ok)) (joinRanges (singleton row438ok) (singleton row439ok)))) (joinRanges (joinRanges (joinRanges (singleton row440ok) (singleton row441ok)) (joinRanges (singleton row442ok) (singleton row443ok))) (joinRanges (joinRanges (singleton row444ok) (singleton row445ok)) (joinRanges (singleton row446ok) (singleton row447ok)))))
end Folkman.Solution.RoundTwo.Record
