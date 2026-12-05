import Folkman.Record.Checks.Check2320
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2416ok : ∀ s : OrbitMatrix.Shift, Good 2416 s := by decide +kernel
private theorem row2417ok : ∀ s : OrbitMatrix.Shift, Good 2417 s := by decide +kernel
private theorem row2418ok : ∀ s : OrbitMatrix.Shift, Good 2418 s := by decide +kernel
private theorem row2419ok : ∀ s : OrbitMatrix.Shift, Good 2419 s := by decide +kernel
private theorem row2420ok : ∀ s : OrbitMatrix.Shift, Good 2420 s := by decide +kernel
private theorem row2421ok : ∀ s : OrbitMatrix.Shift, Good 2421 s := by decide +kernel
private theorem row2422ok : ∀ s : OrbitMatrix.Shift, Good 2422 s := by decide +kernel
private theorem row2423ok : ∀ s : OrbitMatrix.Shift, Good 2423 s := by decide +kernel
private theorem row2424ok : ∀ s : OrbitMatrix.Shift, Good 2424 s := by decide +kernel
private theorem row2425ok : ∀ s : OrbitMatrix.Shift, Good 2425 s := by decide +kernel
private theorem row2426ok : ∀ s : OrbitMatrix.Shift, Good 2426 s := by decide +kernel
private theorem row2427ok : ∀ s : OrbitMatrix.Shift, Good 2427 s := by decide +kernel
private theorem row2428ok : ∀ s : OrbitMatrix.Shift, Good 2428 s := by decide +kernel
private theorem row2429ok : ∀ s : OrbitMatrix.Shift, Good 2429 s := by decide +kernel
private theorem row2430ok : ∀ s : OrbitMatrix.Shift, Good 2430 s := by decide +kernel
private theorem row2431ok : ∀ s : OrbitMatrix.Shift, Good 2431 s := by decide +kernel
theorem check2416 : ∀ i, 2416 ≤ i → i < 2432 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2416ok) (singleton row2417ok)) (joinRanges (singleton row2418ok) (singleton row2419ok))) (joinRanges (joinRanges (singleton row2420ok) (singleton row2421ok)) (joinRanges (singleton row2422ok) (singleton row2423ok)))) (joinRanges (joinRanges (joinRanges (singleton row2424ok) (singleton row2425ok)) (joinRanges (singleton row2426ok) (singleton row2427ok))) (joinRanges (joinRanges (singleton row2428ok) (singleton row2429ok)) (joinRanges (singleton row2430ok) (singleton row2431ok)))))
end Folkman.Solution.RoundTwo.Record
