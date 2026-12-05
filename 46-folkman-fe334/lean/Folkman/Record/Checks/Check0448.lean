import Folkman.Record.Checks.Check0352
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row448ok : ∀ s : OrbitMatrix.Shift, Good 448 s := by decide +kernel
private theorem row449ok : ∀ s : OrbitMatrix.Shift, Good 449 s := by decide +kernel
private theorem row450ok : ∀ s : OrbitMatrix.Shift, Good 450 s := by decide +kernel
private theorem row451ok : ∀ s : OrbitMatrix.Shift, Good 451 s := by decide +kernel
private theorem row452ok : ∀ s : OrbitMatrix.Shift, Good 452 s := by decide +kernel
private theorem row453ok : ∀ s : OrbitMatrix.Shift, Good 453 s := by decide +kernel
private theorem row454ok : ∀ s : OrbitMatrix.Shift, Good 454 s := by decide +kernel
private theorem row455ok : ∀ s : OrbitMatrix.Shift, Good 455 s := by decide +kernel
private theorem row456ok : ∀ s : OrbitMatrix.Shift, Good 456 s := by decide +kernel
private theorem row457ok : ∀ s : OrbitMatrix.Shift, Good 457 s := by decide +kernel
private theorem row458ok : ∀ s : OrbitMatrix.Shift, Good 458 s := by decide +kernel
private theorem row459ok : ∀ s : OrbitMatrix.Shift, Good 459 s := by decide +kernel
private theorem row460ok : ∀ s : OrbitMatrix.Shift, Good 460 s := by decide +kernel
private theorem row461ok : ∀ s : OrbitMatrix.Shift, Good 461 s := by decide +kernel
private theorem row462ok : ∀ s : OrbitMatrix.Shift, Good 462 s := by decide +kernel
private theorem row463ok : ∀ s : OrbitMatrix.Shift, Good 463 s := by decide +kernel
theorem check448 : ∀ i, 448 ≤ i → i < 464 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row448ok) (singleton row449ok)) (joinRanges (singleton row450ok) (singleton row451ok))) (joinRanges (joinRanges (singleton row452ok) (singleton row453ok)) (joinRanges (singleton row454ok) (singleton row455ok)))) (joinRanges (joinRanges (joinRanges (singleton row456ok) (singleton row457ok)) (joinRanges (singleton row458ok) (singleton row459ok))) (joinRanges (joinRanges (singleton row460ok) (singleton row461ok)) (joinRanges (singleton row462ok) (singleton row463ok)))))
end Folkman.Solution.RoundTwo.Record
