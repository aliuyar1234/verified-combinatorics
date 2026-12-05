import Folkman.Record.Checks.Check0368
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row464ok : ∀ s : OrbitMatrix.Shift, Good 464 s := by decide +kernel
private theorem row465ok : ∀ s : OrbitMatrix.Shift, Good 465 s := by decide +kernel
private theorem row466ok : ∀ s : OrbitMatrix.Shift, Good 466 s := by decide +kernel
private theorem row467ok : ∀ s : OrbitMatrix.Shift, Good 467 s := by decide +kernel
private theorem row468ok : ∀ s : OrbitMatrix.Shift, Good 468 s := by decide +kernel
private theorem row469ok : ∀ s : OrbitMatrix.Shift, Good 469 s := by decide +kernel
private theorem row470ok : ∀ s : OrbitMatrix.Shift, Good 470 s := by decide +kernel
private theorem row471ok : ∀ s : OrbitMatrix.Shift, Good 471 s := by decide +kernel
private theorem row472ok : ∀ s : OrbitMatrix.Shift, Good 472 s := by decide +kernel
private theorem row473ok : ∀ s : OrbitMatrix.Shift, Good 473 s := by decide +kernel
private theorem row474ok : ∀ s : OrbitMatrix.Shift, Good 474 s := by decide +kernel
private theorem row475ok : ∀ s : OrbitMatrix.Shift, Good 475 s := by decide +kernel
private theorem row476ok : ∀ s : OrbitMatrix.Shift, Good 476 s := by decide +kernel
private theorem row477ok : ∀ s : OrbitMatrix.Shift, Good 477 s := by decide +kernel
private theorem row478ok : ∀ s : OrbitMatrix.Shift, Good 478 s := by decide +kernel
private theorem row479ok : ∀ s : OrbitMatrix.Shift, Good 479 s := by decide +kernel
theorem check464 : ∀ i, 464 ≤ i → i < 480 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row464ok) (singleton row465ok)) (joinRanges (singleton row466ok) (singleton row467ok))) (joinRanges (joinRanges (singleton row468ok) (singleton row469ok)) (joinRanges (singleton row470ok) (singleton row471ok)))) (joinRanges (joinRanges (joinRanges (singleton row472ok) (singleton row473ok)) (joinRanges (singleton row474ok) (singleton row475ok))) (joinRanges (joinRanges (singleton row476ok) (singleton row477ok)) (joinRanges (singleton row478ok) (singleton row479ok)))))
end Folkman.Solution.RoundTwo.Record
