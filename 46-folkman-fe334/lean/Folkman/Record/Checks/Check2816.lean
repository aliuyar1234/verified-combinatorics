import Folkman.Record.Checks.Check2720
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2816ok : ∀ s : OrbitMatrix.Shift, Good 2816 s := by decide +kernel
private theorem row2817ok : ∀ s : OrbitMatrix.Shift, Good 2817 s := by decide +kernel
private theorem row2818ok : ∀ s : OrbitMatrix.Shift, Good 2818 s := by decide +kernel
private theorem row2819ok : ∀ s : OrbitMatrix.Shift, Good 2819 s := by decide +kernel
private theorem row2820ok : ∀ s : OrbitMatrix.Shift, Good 2820 s := by decide +kernel
private theorem row2821ok : ∀ s : OrbitMatrix.Shift, Good 2821 s := by decide +kernel
private theorem row2822ok : ∀ s : OrbitMatrix.Shift, Good 2822 s := by decide +kernel
private theorem row2823ok : ∀ s : OrbitMatrix.Shift, Good 2823 s := by decide +kernel
private theorem row2824ok : ∀ s : OrbitMatrix.Shift, Good 2824 s := by decide +kernel
private theorem row2825ok : ∀ s : OrbitMatrix.Shift, Good 2825 s := by decide +kernel
private theorem row2826ok : ∀ s : OrbitMatrix.Shift, Good 2826 s := by decide +kernel
private theorem row2827ok : ∀ s : OrbitMatrix.Shift, Good 2827 s := by decide +kernel
private theorem row2828ok : ∀ s : OrbitMatrix.Shift, Good 2828 s := by decide +kernel
private theorem row2829ok : ∀ s : OrbitMatrix.Shift, Good 2829 s := by decide +kernel
private theorem row2830ok : ∀ s : OrbitMatrix.Shift, Good 2830 s := by decide +kernel
private theorem row2831ok : ∀ s : OrbitMatrix.Shift, Good 2831 s := by decide +kernel
theorem check2816 : ∀ i, 2816 ≤ i → i < 2832 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2816ok) (singleton row2817ok)) (joinRanges (singleton row2818ok) (singleton row2819ok))) (joinRanges (joinRanges (singleton row2820ok) (singleton row2821ok)) (joinRanges (singleton row2822ok) (singleton row2823ok)))) (joinRanges (joinRanges (joinRanges (singleton row2824ok) (singleton row2825ok)) (joinRanges (singleton row2826ok) (singleton row2827ok))) (joinRanges (joinRanges (singleton row2828ok) (singleton row2829ok)) (joinRanges (singleton row2830ok) (singleton row2831ok)))))
end Folkman.Solution.RoundTwo.Record
