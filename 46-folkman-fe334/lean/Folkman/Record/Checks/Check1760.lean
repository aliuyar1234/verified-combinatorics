import Folkman.Record.Checks.Check1664
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1760ok : ∀ s : OrbitMatrix.Shift, Good 1760 s := by decide +kernel
private theorem row1761ok : ∀ s : OrbitMatrix.Shift, Good 1761 s := by decide +kernel
private theorem row1762ok : ∀ s : OrbitMatrix.Shift, Good 1762 s := by decide +kernel
private theorem row1763ok : ∀ s : OrbitMatrix.Shift, Good 1763 s := by decide +kernel
private theorem row1764ok : ∀ s : OrbitMatrix.Shift, Good 1764 s := by decide +kernel
private theorem row1765ok : ∀ s : OrbitMatrix.Shift, Good 1765 s := by decide +kernel
private theorem row1766ok : ∀ s : OrbitMatrix.Shift, Good 1766 s := by decide +kernel
private theorem row1767ok : ∀ s : OrbitMatrix.Shift, Good 1767 s := by decide +kernel
private theorem row1768ok : ∀ s : OrbitMatrix.Shift, Good 1768 s := by decide +kernel
private theorem row1769ok : ∀ s : OrbitMatrix.Shift, Good 1769 s := by decide +kernel
private theorem row1770ok : ∀ s : OrbitMatrix.Shift, Good 1770 s := by decide +kernel
private theorem row1771ok : ∀ s : OrbitMatrix.Shift, Good 1771 s := by decide +kernel
private theorem row1772ok : ∀ s : OrbitMatrix.Shift, Good 1772 s := by decide +kernel
private theorem row1773ok : ∀ s : OrbitMatrix.Shift, Good 1773 s := by decide +kernel
private theorem row1774ok : ∀ s : OrbitMatrix.Shift, Good 1774 s := by decide +kernel
private theorem row1775ok : ∀ s : OrbitMatrix.Shift, Good 1775 s := by decide +kernel
theorem check1760 : ∀ i, 1760 ≤ i → i < 1776 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1760ok) (singleton row1761ok)) (joinRanges (singleton row1762ok) (singleton row1763ok))) (joinRanges (joinRanges (singleton row1764ok) (singleton row1765ok)) (joinRanges (singleton row1766ok) (singleton row1767ok)))) (joinRanges (joinRanges (joinRanges (singleton row1768ok) (singleton row1769ok)) (joinRanges (singleton row1770ok) (singleton row1771ok))) (joinRanges (joinRanges (singleton row1772ok) (singleton row1773ok)) (joinRanges (singleton row1774ok) (singleton row1775ok)))))
end Folkman.Solution.RoundTwo.Record
