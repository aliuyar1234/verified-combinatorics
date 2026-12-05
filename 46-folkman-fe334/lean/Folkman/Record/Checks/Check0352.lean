import Folkman.Record.Checks.Check0256
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row352ok : ∀ s : OrbitMatrix.Shift, Good 352 s := by decide +kernel
private theorem row353ok : ∀ s : OrbitMatrix.Shift, Good 353 s := by decide +kernel
private theorem row354ok : ∀ s : OrbitMatrix.Shift, Good 354 s := by decide +kernel
private theorem row355ok : ∀ s : OrbitMatrix.Shift, Good 355 s := by decide +kernel
private theorem row356ok : ∀ s : OrbitMatrix.Shift, Good 356 s := by decide +kernel
private theorem row357ok : ∀ s : OrbitMatrix.Shift, Good 357 s := by decide +kernel
private theorem row358ok : ∀ s : OrbitMatrix.Shift, Good 358 s := by decide +kernel
private theorem row359ok : ∀ s : OrbitMatrix.Shift, Good 359 s := by decide +kernel
private theorem row360ok : ∀ s : OrbitMatrix.Shift, Good 360 s := by decide +kernel
private theorem row361ok : ∀ s : OrbitMatrix.Shift, Good 361 s := by decide +kernel
private theorem row362ok : ∀ s : OrbitMatrix.Shift, Good 362 s := by decide +kernel
private theorem row363ok : ∀ s : OrbitMatrix.Shift, Good 363 s := by decide +kernel
private theorem row364ok : ∀ s : OrbitMatrix.Shift, Good 364 s := by decide +kernel
private theorem row365ok : ∀ s : OrbitMatrix.Shift, Good 365 s := by decide +kernel
private theorem row366ok : ∀ s : OrbitMatrix.Shift, Good 366 s := by decide +kernel
private theorem row367ok : ∀ s : OrbitMatrix.Shift, Good 367 s := by decide +kernel
theorem check352 : ∀ i, 352 ≤ i → i < 368 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row352ok) (singleton row353ok)) (joinRanges (singleton row354ok) (singleton row355ok))) (joinRanges (joinRanges (singleton row356ok) (singleton row357ok)) (joinRanges (singleton row358ok) (singleton row359ok)))) (joinRanges (joinRanges (joinRanges (singleton row360ok) (singleton row361ok)) (joinRanges (singleton row362ok) (singleton row363ok))) (joinRanges (joinRanges (singleton row364ok) (singleton row365ok)) (joinRanges (singleton row366ok) (singleton row367ok)))))
end Folkman.Solution.RoundTwo.Record
