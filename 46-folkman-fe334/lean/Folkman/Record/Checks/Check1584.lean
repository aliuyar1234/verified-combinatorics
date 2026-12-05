import Folkman.Record.Checks.Check1488
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1584ok : ∀ s : OrbitMatrix.Shift, Good 1584 s := by decide +kernel
private theorem row1585ok : ∀ s : OrbitMatrix.Shift, Good 1585 s := by decide +kernel
private theorem row1586ok : ∀ s : OrbitMatrix.Shift, Good 1586 s := by decide +kernel
private theorem row1587ok : ∀ s : OrbitMatrix.Shift, Good 1587 s := by decide +kernel
private theorem row1588ok : ∀ s : OrbitMatrix.Shift, Good 1588 s := by decide +kernel
private theorem row1589ok : ∀ s : OrbitMatrix.Shift, Good 1589 s := by decide +kernel
private theorem row1590ok : ∀ s : OrbitMatrix.Shift, Good 1590 s := by decide +kernel
private theorem row1591ok : ∀ s : OrbitMatrix.Shift, Good 1591 s := by decide +kernel
private theorem row1592ok : ∀ s : OrbitMatrix.Shift, Good 1592 s := by decide +kernel
private theorem row1593ok : ∀ s : OrbitMatrix.Shift, Good 1593 s := by decide +kernel
private theorem row1594ok : ∀ s : OrbitMatrix.Shift, Good 1594 s := by decide +kernel
private theorem row1595ok : ∀ s : OrbitMatrix.Shift, Good 1595 s := by decide +kernel
private theorem row1596ok : ∀ s : OrbitMatrix.Shift, Good 1596 s := by decide +kernel
private theorem row1597ok : ∀ s : OrbitMatrix.Shift, Good 1597 s := by decide +kernel
private theorem row1598ok : ∀ s : OrbitMatrix.Shift, Good 1598 s := by decide +kernel
private theorem row1599ok : ∀ s : OrbitMatrix.Shift, Good 1599 s := by decide +kernel
theorem check1584 : ∀ i, 1584 ≤ i → i < 1600 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1584ok) (singleton row1585ok)) (joinRanges (singleton row1586ok) (singleton row1587ok))) (joinRanges (joinRanges (singleton row1588ok) (singleton row1589ok)) (joinRanges (singleton row1590ok) (singleton row1591ok)))) (joinRanges (joinRanges (joinRanges (singleton row1592ok) (singleton row1593ok)) (joinRanges (singleton row1594ok) (singleton row1595ok))) (joinRanges (joinRanges (singleton row1596ok) (singleton row1597ok)) (joinRanges (singleton row1598ok) (singleton row1599ok)))))
end Folkman.Solution.RoundTwo.Record
