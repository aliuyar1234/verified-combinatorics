import Folkman.Record.Checks.Check2784
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2880ok : ∀ s : OrbitMatrix.Shift, Good 2880 s := by decide +kernel
private theorem row2881ok : ∀ s : OrbitMatrix.Shift, Good 2881 s := by decide +kernel
private theorem row2882ok : ∀ s : OrbitMatrix.Shift, Good 2882 s := by decide +kernel
private theorem row2883ok : ∀ s : OrbitMatrix.Shift, Good 2883 s := by decide +kernel
private theorem row2884ok : ∀ s : OrbitMatrix.Shift, Good 2884 s := by decide +kernel
private theorem row2885ok : ∀ s : OrbitMatrix.Shift, Good 2885 s := by decide +kernel
private theorem row2886ok : ∀ s : OrbitMatrix.Shift, Good 2886 s := by decide +kernel
private theorem row2887ok : ∀ s : OrbitMatrix.Shift, Good 2887 s := by decide +kernel
private theorem row2888ok : ∀ s : OrbitMatrix.Shift, Good 2888 s := by decide +kernel
private theorem row2889ok : ∀ s : OrbitMatrix.Shift, Good 2889 s := by decide +kernel
private theorem row2890ok : ∀ s : OrbitMatrix.Shift, Good 2890 s := by decide +kernel
private theorem row2891ok : ∀ s : OrbitMatrix.Shift, Good 2891 s := by decide +kernel
private theorem row2892ok : ∀ s : OrbitMatrix.Shift, Good 2892 s := by decide +kernel
private theorem row2893ok : ∀ s : OrbitMatrix.Shift, Good 2893 s := by decide +kernel
private theorem row2894ok : ∀ s : OrbitMatrix.Shift, Good 2894 s := by decide +kernel
private theorem row2895ok : ∀ s : OrbitMatrix.Shift, Good 2895 s := by decide +kernel
theorem check2880 : ∀ i, 2880 ≤ i → i < 2896 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2880ok) (singleton row2881ok)) (joinRanges (singleton row2882ok) (singleton row2883ok))) (joinRanges (joinRanges (singleton row2884ok) (singleton row2885ok)) (joinRanges (singleton row2886ok) (singleton row2887ok)))) (joinRanges (joinRanges (joinRanges (singleton row2888ok) (singleton row2889ok)) (joinRanges (singleton row2890ok) (singleton row2891ok))) (joinRanges (joinRanges (singleton row2892ok) (singleton row2893ok)) (joinRanges (singleton row2894ok) (singleton row2895ok)))))
end Folkman.Solution.RoundTwo.Record
