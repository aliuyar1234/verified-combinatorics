import Folkman.Record.Checks.Check1504
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1600ok : ∀ s : OrbitMatrix.Shift, Good 1600 s := by decide +kernel
private theorem row1601ok : ∀ s : OrbitMatrix.Shift, Good 1601 s := by decide +kernel
private theorem row1602ok : ∀ s : OrbitMatrix.Shift, Good 1602 s := by decide +kernel
private theorem row1603ok : ∀ s : OrbitMatrix.Shift, Good 1603 s := by decide +kernel
private theorem row1604ok : ∀ s : OrbitMatrix.Shift, Good 1604 s := by decide +kernel
private theorem row1605ok : ∀ s : OrbitMatrix.Shift, Good 1605 s := by decide +kernel
private theorem row1606ok : ∀ s : OrbitMatrix.Shift, Good 1606 s := by decide +kernel
private theorem row1607ok : ∀ s : OrbitMatrix.Shift, Good 1607 s := by decide +kernel
private theorem row1608ok : ∀ s : OrbitMatrix.Shift, Good 1608 s := by decide +kernel
private theorem row1609ok : ∀ s : OrbitMatrix.Shift, Good 1609 s := by decide +kernel
private theorem row1610ok : ∀ s : OrbitMatrix.Shift, Good 1610 s := by decide +kernel
private theorem row1611ok : ∀ s : OrbitMatrix.Shift, Good 1611 s := by decide +kernel
private theorem row1612ok : ∀ s : OrbitMatrix.Shift, Good 1612 s := by decide +kernel
private theorem row1613ok : ∀ s : OrbitMatrix.Shift, Good 1613 s := by decide +kernel
private theorem row1614ok : ∀ s : OrbitMatrix.Shift, Good 1614 s := by decide +kernel
private theorem row1615ok : ∀ s : OrbitMatrix.Shift, Good 1615 s := by decide +kernel
theorem check1600 : ∀ i, 1600 ≤ i → i < 1616 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1600ok) (singleton row1601ok)) (joinRanges (singleton row1602ok) (singleton row1603ok))) (joinRanges (joinRanges (singleton row1604ok) (singleton row1605ok)) (joinRanges (singleton row1606ok) (singleton row1607ok)))) (joinRanges (joinRanges (joinRanges (singleton row1608ok) (singleton row1609ok)) (joinRanges (singleton row1610ok) (singleton row1611ok))) (joinRanges (joinRanges (singleton row1612ok) (singleton row1613ok)) (joinRanges (singleton row1614ok) (singleton row1615ok)))))
end Folkman.Solution.RoundTwo.Record
