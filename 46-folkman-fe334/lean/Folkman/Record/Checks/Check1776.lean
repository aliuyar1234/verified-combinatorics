import Folkman.Record.Checks.Check1680
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1776ok : ∀ s : OrbitMatrix.Shift, Good 1776 s := by decide +kernel
private theorem row1777ok : ∀ s : OrbitMatrix.Shift, Good 1777 s := by decide +kernel
private theorem row1778ok : ∀ s : OrbitMatrix.Shift, Good 1778 s := by decide +kernel
private theorem row1779ok : ∀ s : OrbitMatrix.Shift, Good 1779 s := by decide +kernel
private theorem row1780ok : ∀ s : OrbitMatrix.Shift, Good 1780 s := by decide +kernel
private theorem row1781ok : ∀ s : OrbitMatrix.Shift, Good 1781 s := by decide +kernel
private theorem row1782ok : ∀ s : OrbitMatrix.Shift, Good 1782 s := by decide +kernel
private theorem row1783ok : ∀ s : OrbitMatrix.Shift, Good 1783 s := by decide +kernel
private theorem row1784ok : ∀ s : OrbitMatrix.Shift, Good 1784 s := by decide +kernel
private theorem row1785ok : ∀ s : OrbitMatrix.Shift, Good 1785 s := by decide +kernel
private theorem row1786ok : ∀ s : OrbitMatrix.Shift, Good 1786 s := by decide +kernel
private theorem row1787ok : ∀ s : OrbitMatrix.Shift, Good 1787 s := by decide +kernel
private theorem row1788ok : ∀ s : OrbitMatrix.Shift, Good 1788 s := by decide +kernel
private theorem row1789ok : ∀ s : OrbitMatrix.Shift, Good 1789 s := by decide +kernel
private theorem row1790ok : ∀ s : OrbitMatrix.Shift, Good 1790 s := by decide +kernel
private theorem row1791ok : ∀ s : OrbitMatrix.Shift, Good 1791 s := by decide +kernel
theorem check1776 : ∀ i, 1776 ≤ i → i < 1792 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1776ok) (singleton row1777ok)) (joinRanges (singleton row1778ok) (singleton row1779ok))) (joinRanges (joinRanges (singleton row1780ok) (singleton row1781ok)) (joinRanges (singleton row1782ok) (singleton row1783ok)))) (joinRanges (joinRanges (joinRanges (singleton row1784ok) (singleton row1785ok)) (joinRanges (singleton row1786ok) (singleton row1787ok))) (joinRanges (joinRanges (singleton row1788ok) (singleton row1789ok)) (joinRanges (singleton row1790ok) (singleton row1791ok)))))
end Folkman.Solution.RoundTwo.Record
