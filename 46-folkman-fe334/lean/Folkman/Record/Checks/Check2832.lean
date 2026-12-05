import Folkman.Record.Checks.Check2736
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2832ok : ∀ s : OrbitMatrix.Shift, Good 2832 s := by decide +kernel
private theorem row2833ok : ∀ s : OrbitMatrix.Shift, Good 2833 s := by decide +kernel
private theorem row2834ok : ∀ s : OrbitMatrix.Shift, Good 2834 s := by decide +kernel
private theorem row2835ok : ∀ s : OrbitMatrix.Shift, Good 2835 s := by decide +kernel
private theorem row2836ok : ∀ s : OrbitMatrix.Shift, Good 2836 s := by decide +kernel
private theorem row2837ok : ∀ s : OrbitMatrix.Shift, Good 2837 s := by decide +kernel
private theorem row2838ok : ∀ s : OrbitMatrix.Shift, Good 2838 s := by decide +kernel
private theorem row2839ok : ∀ s : OrbitMatrix.Shift, Good 2839 s := by decide +kernel
private theorem row2840ok : ∀ s : OrbitMatrix.Shift, Good 2840 s := by decide +kernel
private theorem row2841ok : ∀ s : OrbitMatrix.Shift, Good 2841 s := by decide +kernel
private theorem row2842ok : ∀ s : OrbitMatrix.Shift, Good 2842 s := by decide +kernel
private theorem row2843ok : ∀ s : OrbitMatrix.Shift, Good 2843 s := by decide +kernel
private theorem row2844ok : ∀ s : OrbitMatrix.Shift, Good 2844 s := by decide +kernel
private theorem row2845ok : ∀ s : OrbitMatrix.Shift, Good 2845 s := by decide +kernel
private theorem row2846ok : ∀ s : OrbitMatrix.Shift, Good 2846 s := by decide +kernel
private theorem row2847ok : ∀ s : OrbitMatrix.Shift, Good 2847 s := by decide +kernel
theorem check2832 : ∀ i, 2832 ≤ i → i < 2848 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2832ok) (singleton row2833ok)) (joinRanges (singleton row2834ok) (singleton row2835ok))) (joinRanges (joinRanges (singleton row2836ok) (singleton row2837ok)) (joinRanges (singleton row2838ok) (singleton row2839ok)))) (joinRanges (joinRanges (joinRanges (singleton row2840ok) (singleton row2841ok)) (joinRanges (singleton row2842ok) (singleton row2843ok))) (joinRanges (joinRanges (singleton row2844ok) (singleton row2845ok)) (joinRanges (singleton row2846ok) (singleton row2847ok)))))
end Folkman.Solution.RoundTwo.Record
