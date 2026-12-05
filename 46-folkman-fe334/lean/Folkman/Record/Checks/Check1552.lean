import Folkman.Record.Checks.Check1456
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1552ok : ∀ s : OrbitMatrix.Shift, Good 1552 s := by decide +kernel
private theorem row1553ok : ∀ s : OrbitMatrix.Shift, Good 1553 s := by decide +kernel
private theorem row1554ok : ∀ s : OrbitMatrix.Shift, Good 1554 s := by decide +kernel
private theorem row1555ok : ∀ s : OrbitMatrix.Shift, Good 1555 s := by decide +kernel
private theorem row1556ok : ∀ s : OrbitMatrix.Shift, Good 1556 s := by decide +kernel
private theorem row1557ok : ∀ s : OrbitMatrix.Shift, Good 1557 s := by decide +kernel
private theorem row1558ok : ∀ s : OrbitMatrix.Shift, Good 1558 s := by decide +kernel
private theorem row1559ok : ∀ s : OrbitMatrix.Shift, Good 1559 s := by decide +kernel
private theorem row1560ok : ∀ s : OrbitMatrix.Shift, Good 1560 s := by decide +kernel
private theorem row1561ok : ∀ s : OrbitMatrix.Shift, Good 1561 s := by decide +kernel
private theorem row1562ok : ∀ s : OrbitMatrix.Shift, Good 1562 s := by decide +kernel
private theorem row1563ok : ∀ s : OrbitMatrix.Shift, Good 1563 s := by decide +kernel
private theorem row1564ok : ∀ s : OrbitMatrix.Shift, Good 1564 s := by decide +kernel
private theorem row1565ok : ∀ s : OrbitMatrix.Shift, Good 1565 s := by decide +kernel
private theorem row1566ok : ∀ s : OrbitMatrix.Shift, Good 1566 s := by decide +kernel
private theorem row1567ok : ∀ s : OrbitMatrix.Shift, Good 1567 s := by decide +kernel
theorem check1552 : ∀ i, 1552 ≤ i → i < 1568 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1552ok) (singleton row1553ok)) (joinRanges (singleton row1554ok) (singleton row1555ok))) (joinRanges (joinRanges (singleton row1556ok) (singleton row1557ok)) (joinRanges (singleton row1558ok) (singleton row1559ok)))) (joinRanges (joinRanges (joinRanges (singleton row1560ok) (singleton row1561ok)) (joinRanges (singleton row1562ok) (singleton row1563ok))) (joinRanges (joinRanges (singleton row1564ok) (singleton row1565ok)) (joinRanges (singleton row1566ok) (singleton row1567ok)))))
end Folkman.Solution.RoundTwo.Record
