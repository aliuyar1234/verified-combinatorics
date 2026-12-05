import Folkman.Record.Checks.Check1520
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1616ok : ∀ s : OrbitMatrix.Shift, Good 1616 s := by decide +kernel
private theorem row1617ok : ∀ s : OrbitMatrix.Shift, Good 1617 s := by decide +kernel
private theorem row1618ok : ∀ s : OrbitMatrix.Shift, Good 1618 s := by decide +kernel
private theorem row1619ok : ∀ s : OrbitMatrix.Shift, Good 1619 s := by decide +kernel
private theorem row1620ok : ∀ s : OrbitMatrix.Shift, Good 1620 s := by decide +kernel
private theorem row1621ok : ∀ s : OrbitMatrix.Shift, Good 1621 s := by decide +kernel
private theorem row1622ok : ∀ s : OrbitMatrix.Shift, Good 1622 s := by decide +kernel
private theorem row1623ok : ∀ s : OrbitMatrix.Shift, Good 1623 s := by decide +kernel
private theorem row1624ok : ∀ s : OrbitMatrix.Shift, Good 1624 s := by decide +kernel
private theorem row1625ok : ∀ s : OrbitMatrix.Shift, Good 1625 s := by decide +kernel
private theorem row1626ok : ∀ s : OrbitMatrix.Shift, Good 1626 s := by decide +kernel
private theorem row1627ok : ∀ s : OrbitMatrix.Shift, Good 1627 s := by decide +kernel
private theorem row1628ok : ∀ s : OrbitMatrix.Shift, Good 1628 s := by decide +kernel
private theorem row1629ok : ∀ s : OrbitMatrix.Shift, Good 1629 s := by decide +kernel
private theorem row1630ok : ∀ s : OrbitMatrix.Shift, Good 1630 s := by decide +kernel
private theorem row1631ok : ∀ s : OrbitMatrix.Shift, Good 1631 s := by decide +kernel
theorem check1616 : ∀ i, 1616 ≤ i → i < 1632 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1616ok) (singleton row1617ok)) (joinRanges (singleton row1618ok) (singleton row1619ok))) (joinRanges (joinRanges (singleton row1620ok) (singleton row1621ok)) (joinRanges (singleton row1622ok) (singleton row1623ok)))) (joinRanges (joinRanges (joinRanges (singleton row1624ok) (singleton row1625ok)) (joinRanges (singleton row1626ok) (singleton row1627ok))) (joinRanges (joinRanges (singleton row1628ok) (singleton row1629ok)) (joinRanges (singleton row1630ok) (singleton row1631ok)))))
end Folkman.Solution.RoundTwo.Record
