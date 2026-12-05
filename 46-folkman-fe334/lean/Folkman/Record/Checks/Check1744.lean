import Folkman.Record.Checks.Check1648
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1744ok : ∀ s : OrbitMatrix.Shift, Good 1744 s := by decide +kernel
private theorem row1745ok : ∀ s : OrbitMatrix.Shift, Good 1745 s := by decide +kernel
private theorem row1746ok : ∀ s : OrbitMatrix.Shift, Good 1746 s := by decide +kernel
private theorem row1747ok : ∀ s : OrbitMatrix.Shift, Good 1747 s := by decide +kernel
private theorem row1748ok : ∀ s : OrbitMatrix.Shift, Good 1748 s := by decide +kernel
private theorem row1749ok : ∀ s : OrbitMatrix.Shift, Good 1749 s := by decide +kernel
private theorem row1750ok : ∀ s : OrbitMatrix.Shift, Good 1750 s := by decide +kernel
private theorem row1751ok : ∀ s : OrbitMatrix.Shift, Good 1751 s := by decide +kernel
private theorem row1752ok : ∀ s : OrbitMatrix.Shift, Good 1752 s := by decide +kernel
private theorem row1753ok : ∀ s : OrbitMatrix.Shift, Good 1753 s := by decide +kernel
private theorem row1754ok : ∀ s : OrbitMatrix.Shift, Good 1754 s := by decide +kernel
private theorem row1755ok : ∀ s : OrbitMatrix.Shift, Good 1755 s := by decide +kernel
private theorem row1756ok : ∀ s : OrbitMatrix.Shift, Good 1756 s := by decide +kernel
private theorem row1757ok : ∀ s : OrbitMatrix.Shift, Good 1757 s := by decide +kernel
private theorem row1758ok : ∀ s : OrbitMatrix.Shift, Good 1758 s := by decide +kernel
private theorem row1759ok : ∀ s : OrbitMatrix.Shift, Good 1759 s := by decide +kernel
theorem check1744 : ∀ i, 1744 ≤ i → i < 1760 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1744ok) (singleton row1745ok)) (joinRanges (singleton row1746ok) (singleton row1747ok))) (joinRanges (joinRanges (singleton row1748ok) (singleton row1749ok)) (joinRanges (singleton row1750ok) (singleton row1751ok)))) (joinRanges (joinRanges (joinRanges (singleton row1752ok) (singleton row1753ok)) (joinRanges (singleton row1754ok) (singleton row1755ok))) (joinRanges (joinRanges (singleton row1756ok) (singleton row1757ok)) (joinRanges (singleton row1758ok) (singleton row1759ok)))))
end Folkman.Solution.RoundTwo.Record
