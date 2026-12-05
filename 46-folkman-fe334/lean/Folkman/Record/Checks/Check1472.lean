import Folkman.Record.Checks.Check1376
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1472ok : ∀ s : OrbitMatrix.Shift, Good 1472 s := by decide +kernel
private theorem row1473ok : ∀ s : OrbitMatrix.Shift, Good 1473 s := by decide +kernel
private theorem row1474ok : ∀ s : OrbitMatrix.Shift, Good 1474 s := by decide +kernel
private theorem row1475ok : ∀ s : OrbitMatrix.Shift, Good 1475 s := by decide +kernel
private theorem row1476ok : ∀ s : OrbitMatrix.Shift, Good 1476 s := by decide +kernel
private theorem row1477ok : ∀ s : OrbitMatrix.Shift, Good 1477 s := by decide +kernel
private theorem row1478ok : ∀ s : OrbitMatrix.Shift, Good 1478 s := by decide +kernel
private theorem row1479ok : ∀ s : OrbitMatrix.Shift, Good 1479 s := by decide +kernel
private theorem row1480ok : ∀ s : OrbitMatrix.Shift, Good 1480 s := by decide +kernel
private theorem row1481ok : ∀ s : OrbitMatrix.Shift, Good 1481 s := by decide +kernel
private theorem row1482ok : ∀ s : OrbitMatrix.Shift, Good 1482 s := by decide +kernel
private theorem row1483ok : ∀ s : OrbitMatrix.Shift, Good 1483 s := by decide +kernel
private theorem row1484ok : ∀ s : OrbitMatrix.Shift, Good 1484 s := by decide +kernel
private theorem row1485ok : ∀ s : OrbitMatrix.Shift, Good 1485 s := by decide +kernel
private theorem row1486ok : ∀ s : OrbitMatrix.Shift, Good 1486 s := by decide +kernel
private theorem row1487ok : ∀ s : OrbitMatrix.Shift, Good 1487 s := by decide +kernel
theorem check1472 : ∀ i, 1472 ≤ i → i < 1488 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1472ok) (singleton row1473ok)) (joinRanges (singleton row1474ok) (singleton row1475ok))) (joinRanges (joinRanges (singleton row1476ok) (singleton row1477ok)) (joinRanges (singleton row1478ok) (singleton row1479ok)))) (joinRanges (joinRanges (joinRanges (singleton row1480ok) (singleton row1481ok)) (joinRanges (singleton row1482ok) (singleton row1483ok))) (joinRanges (joinRanges (singleton row1484ok) (singleton row1485ok)) (joinRanges (singleton row1486ok) (singleton row1487ok)))))
end Folkman.Solution.RoundTwo.Record
