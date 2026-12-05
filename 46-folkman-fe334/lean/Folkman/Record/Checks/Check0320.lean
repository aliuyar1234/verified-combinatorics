import Folkman.Record.Checks.Check0224
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row320ok : ∀ s : OrbitMatrix.Shift, Good 320 s := by decide +kernel
private theorem row321ok : ∀ s : OrbitMatrix.Shift, Good 321 s := by decide +kernel
private theorem row322ok : ∀ s : OrbitMatrix.Shift, Good 322 s := by decide +kernel
private theorem row323ok : ∀ s : OrbitMatrix.Shift, Good 323 s := by decide +kernel
private theorem row324ok : ∀ s : OrbitMatrix.Shift, Good 324 s := by decide +kernel
private theorem row325ok : ∀ s : OrbitMatrix.Shift, Good 325 s := by decide +kernel
private theorem row326ok : ∀ s : OrbitMatrix.Shift, Good 326 s := by decide +kernel
private theorem row327ok : ∀ s : OrbitMatrix.Shift, Good 327 s := by decide +kernel
private theorem row328ok : ∀ s : OrbitMatrix.Shift, Good 328 s := by decide +kernel
private theorem row329ok : ∀ s : OrbitMatrix.Shift, Good 329 s := by decide +kernel
private theorem row330ok : ∀ s : OrbitMatrix.Shift, Good 330 s := by decide +kernel
private theorem row331ok : ∀ s : OrbitMatrix.Shift, Good 331 s := by decide +kernel
private theorem row332ok : ∀ s : OrbitMatrix.Shift, Good 332 s := by decide +kernel
private theorem row333ok : ∀ s : OrbitMatrix.Shift, Good 333 s := by decide +kernel
private theorem row334ok : ∀ s : OrbitMatrix.Shift, Good 334 s := by decide +kernel
private theorem row335ok : ∀ s : OrbitMatrix.Shift, Good 335 s := by decide +kernel
theorem check320 : ∀ i, 320 ≤ i → i < 336 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row320ok) (singleton row321ok)) (joinRanges (singleton row322ok) (singleton row323ok))) (joinRanges (joinRanges (singleton row324ok) (singleton row325ok)) (joinRanges (singleton row326ok) (singleton row327ok)))) (joinRanges (joinRanges (joinRanges (singleton row328ok) (singleton row329ok)) (joinRanges (singleton row330ok) (singleton row331ok))) (joinRanges (joinRanges (singleton row332ok) (singleton row333ok)) (joinRanges (singleton row334ok) (singleton row335ok)))))
end Folkman.Solution.RoundTwo.Record
