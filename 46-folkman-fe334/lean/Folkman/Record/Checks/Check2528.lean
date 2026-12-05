import Folkman.Record.Checks.Check2432
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2528ok : ∀ s : OrbitMatrix.Shift, Good 2528 s := by decide +kernel
private theorem row2529ok : ∀ s : OrbitMatrix.Shift, Good 2529 s := by decide +kernel
private theorem row2530ok : ∀ s : OrbitMatrix.Shift, Good 2530 s := by decide +kernel
private theorem row2531ok : ∀ s : OrbitMatrix.Shift, Good 2531 s := by decide +kernel
private theorem row2532ok : ∀ s : OrbitMatrix.Shift, Good 2532 s := by decide +kernel
private theorem row2533ok : ∀ s : OrbitMatrix.Shift, Good 2533 s := by decide +kernel
private theorem row2534ok : ∀ s : OrbitMatrix.Shift, Good 2534 s := by decide +kernel
private theorem row2535ok : ∀ s : OrbitMatrix.Shift, Good 2535 s := by decide +kernel
private theorem row2536ok : ∀ s : OrbitMatrix.Shift, Good 2536 s := by decide +kernel
private theorem row2537ok : ∀ s : OrbitMatrix.Shift, Good 2537 s := by decide +kernel
private theorem row2538ok : ∀ s : OrbitMatrix.Shift, Good 2538 s := by decide +kernel
private theorem row2539ok : ∀ s : OrbitMatrix.Shift, Good 2539 s := by decide +kernel
private theorem row2540ok : ∀ s : OrbitMatrix.Shift, Good 2540 s := by decide +kernel
private theorem row2541ok : ∀ s : OrbitMatrix.Shift, Good 2541 s := by decide +kernel
private theorem row2542ok : ∀ s : OrbitMatrix.Shift, Good 2542 s := by decide +kernel
private theorem row2543ok : ∀ s : OrbitMatrix.Shift, Good 2543 s := by decide +kernel
theorem check2528 : ∀ i, 2528 ≤ i → i < 2544 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2528ok) (singleton row2529ok)) (joinRanges (singleton row2530ok) (singleton row2531ok))) (joinRanges (joinRanges (singleton row2532ok) (singleton row2533ok)) (joinRanges (singleton row2534ok) (singleton row2535ok)))) (joinRanges (joinRanges (joinRanges (singleton row2536ok) (singleton row2537ok)) (joinRanges (singleton row2538ok) (singleton row2539ok))) (joinRanges (joinRanges (singleton row2540ok) (singleton row2541ok)) (joinRanges (singleton row2542ok) (singleton row2543ok)))))
end Folkman.Solution.RoundTwo.Record
