import Folkman.Record.Checks.Check2336
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2432ok : ∀ s : OrbitMatrix.Shift, Good 2432 s := by decide +kernel
private theorem row2433ok : ∀ s : OrbitMatrix.Shift, Good 2433 s := by decide +kernel
private theorem row2434ok : ∀ s : OrbitMatrix.Shift, Good 2434 s := by decide +kernel
private theorem row2435ok : ∀ s : OrbitMatrix.Shift, Good 2435 s := by decide +kernel
private theorem row2436ok : ∀ s : OrbitMatrix.Shift, Good 2436 s := by decide +kernel
private theorem row2437ok : ∀ s : OrbitMatrix.Shift, Good 2437 s := by decide +kernel
private theorem row2438ok : ∀ s : OrbitMatrix.Shift, Good 2438 s := by decide +kernel
private theorem row2439ok : ∀ s : OrbitMatrix.Shift, Good 2439 s := by decide +kernel
private theorem row2440ok : ∀ s : OrbitMatrix.Shift, Good 2440 s := by decide +kernel
private theorem row2441ok : ∀ s : OrbitMatrix.Shift, Good 2441 s := by decide +kernel
private theorem row2442ok : ∀ s : OrbitMatrix.Shift, Good 2442 s := by decide +kernel
private theorem row2443ok : ∀ s : OrbitMatrix.Shift, Good 2443 s := by decide +kernel
private theorem row2444ok : ∀ s : OrbitMatrix.Shift, Good 2444 s := by decide +kernel
private theorem row2445ok : ∀ s : OrbitMatrix.Shift, Good 2445 s := by decide +kernel
private theorem row2446ok : ∀ s : OrbitMatrix.Shift, Good 2446 s := by decide +kernel
private theorem row2447ok : ∀ s : OrbitMatrix.Shift, Good 2447 s := by decide +kernel
theorem check2432 : ∀ i, 2432 ≤ i → i < 2448 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2432ok) (singleton row2433ok)) (joinRanges (singleton row2434ok) (singleton row2435ok))) (joinRanges (joinRanges (singleton row2436ok) (singleton row2437ok)) (joinRanges (singleton row2438ok) (singleton row2439ok)))) (joinRanges (joinRanges (joinRanges (singleton row2440ok) (singleton row2441ok)) (joinRanges (singleton row2442ok) (singleton row2443ok))) (joinRanges (joinRanges (singleton row2444ok) (singleton row2445ok)) (joinRanges (singleton row2446ok) (singleton row2447ok)))))
end Folkman.Solution.RoundTwo.Record
