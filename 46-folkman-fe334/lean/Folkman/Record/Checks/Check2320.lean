import Folkman.Record.Checks.Check2224
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2320ok : ∀ s : OrbitMatrix.Shift, Good 2320 s := by decide +kernel
private theorem row2321ok : ∀ s : OrbitMatrix.Shift, Good 2321 s := by decide +kernel
private theorem row2322ok : ∀ s : OrbitMatrix.Shift, Good 2322 s := by decide +kernel
private theorem row2323ok : ∀ s : OrbitMatrix.Shift, Good 2323 s := by decide +kernel
private theorem row2324ok : ∀ s : OrbitMatrix.Shift, Good 2324 s := by decide +kernel
private theorem row2325ok : ∀ s : OrbitMatrix.Shift, Good 2325 s := by decide +kernel
private theorem row2326ok : ∀ s : OrbitMatrix.Shift, Good 2326 s := by decide +kernel
private theorem row2327ok : ∀ s : OrbitMatrix.Shift, Good 2327 s := by decide +kernel
private theorem row2328ok : ∀ s : OrbitMatrix.Shift, Good 2328 s := by decide +kernel
private theorem row2329ok : ∀ s : OrbitMatrix.Shift, Good 2329 s := by decide +kernel
private theorem row2330ok : ∀ s : OrbitMatrix.Shift, Good 2330 s := by decide +kernel
private theorem row2331ok : ∀ s : OrbitMatrix.Shift, Good 2331 s := by decide +kernel
private theorem row2332ok : ∀ s : OrbitMatrix.Shift, Good 2332 s := by decide +kernel
private theorem row2333ok : ∀ s : OrbitMatrix.Shift, Good 2333 s := by decide +kernel
private theorem row2334ok : ∀ s : OrbitMatrix.Shift, Good 2334 s := by decide +kernel
private theorem row2335ok : ∀ s : OrbitMatrix.Shift, Good 2335 s := by decide +kernel
theorem check2320 : ∀ i, 2320 ≤ i → i < 2336 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2320ok) (singleton row2321ok)) (joinRanges (singleton row2322ok) (singleton row2323ok))) (joinRanges (joinRanges (singleton row2324ok) (singleton row2325ok)) (joinRanges (singleton row2326ok) (singleton row2327ok)))) (joinRanges (joinRanges (joinRanges (singleton row2328ok) (singleton row2329ok)) (joinRanges (singleton row2330ok) (singleton row2331ok))) (joinRanges (joinRanges (singleton row2332ok) (singleton row2333ok)) (joinRanges (singleton row2334ok) (singleton row2335ok)))))
end Folkman.Solution.RoundTwo.Record
