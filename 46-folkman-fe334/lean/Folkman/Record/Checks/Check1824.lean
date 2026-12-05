import Folkman.Record.Checks.Check1728
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1824ok : ∀ s : OrbitMatrix.Shift, Good 1824 s := by decide +kernel
private theorem row1825ok : ∀ s : OrbitMatrix.Shift, Good 1825 s := by decide +kernel
private theorem row1826ok : ∀ s : OrbitMatrix.Shift, Good 1826 s := by decide +kernel
private theorem row1827ok : ∀ s : OrbitMatrix.Shift, Good 1827 s := by decide +kernel
private theorem row1828ok : ∀ s : OrbitMatrix.Shift, Good 1828 s := by decide +kernel
private theorem row1829ok : ∀ s : OrbitMatrix.Shift, Good 1829 s := by decide +kernel
private theorem row1830ok : ∀ s : OrbitMatrix.Shift, Good 1830 s := by decide +kernel
private theorem row1831ok : ∀ s : OrbitMatrix.Shift, Good 1831 s := by decide +kernel
private theorem row1832ok : ∀ s : OrbitMatrix.Shift, Good 1832 s := by decide +kernel
private theorem row1833ok : ∀ s : OrbitMatrix.Shift, Good 1833 s := by decide +kernel
private theorem row1834ok : ∀ s : OrbitMatrix.Shift, Good 1834 s := by decide +kernel
private theorem row1835ok : ∀ s : OrbitMatrix.Shift, Good 1835 s := by decide +kernel
private theorem row1836ok : ∀ s : OrbitMatrix.Shift, Good 1836 s := by decide +kernel
private theorem row1837ok : ∀ s : OrbitMatrix.Shift, Good 1837 s := by decide +kernel
private theorem row1838ok : ∀ s : OrbitMatrix.Shift, Good 1838 s := by decide +kernel
private theorem row1839ok : ∀ s : OrbitMatrix.Shift, Good 1839 s := by decide +kernel
theorem check1824 : ∀ i, 1824 ≤ i → i < 1840 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1824ok) (singleton row1825ok)) (joinRanges (singleton row1826ok) (singleton row1827ok))) (joinRanges (joinRanges (singleton row1828ok) (singleton row1829ok)) (joinRanges (singleton row1830ok) (singleton row1831ok)))) (joinRanges (joinRanges (joinRanges (singleton row1832ok) (singleton row1833ok)) (joinRanges (singleton row1834ok) (singleton row1835ok))) (joinRanges (joinRanges (singleton row1836ok) (singleton row1837ok)) (joinRanges (singleton row1838ok) (singleton row1839ok)))))
end Folkman.Solution.RoundTwo.Record
