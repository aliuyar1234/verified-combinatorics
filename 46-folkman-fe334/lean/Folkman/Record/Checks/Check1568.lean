import Folkman.Record.Checks.Check1472
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1568ok : ∀ s : OrbitMatrix.Shift, Good 1568 s := by decide +kernel
private theorem row1569ok : ∀ s : OrbitMatrix.Shift, Good 1569 s := by decide +kernel
private theorem row1570ok : ∀ s : OrbitMatrix.Shift, Good 1570 s := by decide +kernel
private theorem row1571ok : ∀ s : OrbitMatrix.Shift, Good 1571 s := by decide +kernel
private theorem row1572ok : ∀ s : OrbitMatrix.Shift, Good 1572 s := by decide +kernel
private theorem row1573ok : ∀ s : OrbitMatrix.Shift, Good 1573 s := by decide +kernel
private theorem row1574ok : ∀ s : OrbitMatrix.Shift, Good 1574 s := by decide +kernel
private theorem row1575ok : ∀ s : OrbitMatrix.Shift, Good 1575 s := by decide +kernel
private theorem row1576ok : ∀ s : OrbitMatrix.Shift, Good 1576 s := by decide +kernel
private theorem row1577ok : ∀ s : OrbitMatrix.Shift, Good 1577 s := by decide +kernel
private theorem row1578ok : ∀ s : OrbitMatrix.Shift, Good 1578 s := by decide +kernel
private theorem row1579ok : ∀ s : OrbitMatrix.Shift, Good 1579 s := by decide +kernel
private theorem row1580ok : ∀ s : OrbitMatrix.Shift, Good 1580 s := by decide +kernel
private theorem row1581ok : ∀ s : OrbitMatrix.Shift, Good 1581 s := by decide +kernel
private theorem row1582ok : ∀ s : OrbitMatrix.Shift, Good 1582 s := by decide +kernel
private theorem row1583ok : ∀ s : OrbitMatrix.Shift, Good 1583 s := by decide +kernel
theorem check1568 : ∀ i, 1568 ≤ i → i < 1584 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1568ok) (singleton row1569ok)) (joinRanges (singleton row1570ok) (singleton row1571ok))) (joinRanges (joinRanges (singleton row1572ok) (singleton row1573ok)) (joinRanges (singleton row1574ok) (singleton row1575ok)))) (joinRanges (joinRanges (joinRanges (singleton row1576ok) (singleton row1577ok)) (joinRanges (singleton row1578ok) (singleton row1579ok))) (joinRanges (joinRanges (singleton row1580ok) (singleton row1581ok)) (joinRanges (singleton row1582ok) (singleton row1583ok)))))
end Folkman.Solution.RoundTwo.Record
