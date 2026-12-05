import Folkman.Record.Checks.Check2832
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2928ok : ∀ s : OrbitMatrix.Shift, Good 2928 s := by decide +kernel
private theorem row2929ok : ∀ s : OrbitMatrix.Shift, Good 2929 s := by decide +kernel
private theorem row2930ok : ∀ s : OrbitMatrix.Shift, Good 2930 s := by decide +kernel
private theorem row2931ok : ∀ s : OrbitMatrix.Shift, Good 2931 s := by decide +kernel
private theorem row2932ok : ∀ s : OrbitMatrix.Shift, Good 2932 s := by decide +kernel
private theorem row2933ok : ∀ s : OrbitMatrix.Shift, Good 2933 s := by decide +kernel
private theorem row2934ok : ∀ s : OrbitMatrix.Shift, Good 2934 s := by decide +kernel
private theorem row2935ok : ∀ s : OrbitMatrix.Shift, Good 2935 s := by decide +kernel
private theorem row2936ok : ∀ s : OrbitMatrix.Shift, Good 2936 s := by decide +kernel
private theorem row2937ok : ∀ s : OrbitMatrix.Shift, Good 2937 s := by decide +kernel
private theorem row2938ok : ∀ s : OrbitMatrix.Shift, Good 2938 s := by decide +kernel
private theorem row2939ok : ∀ s : OrbitMatrix.Shift, Good 2939 s := by decide +kernel
private theorem row2940ok : ∀ s : OrbitMatrix.Shift, Good 2940 s := by decide +kernel
private theorem row2941ok : ∀ s : OrbitMatrix.Shift, Good 2941 s := by decide +kernel
private theorem row2942ok : ∀ s : OrbitMatrix.Shift, Good 2942 s := by decide +kernel
private theorem row2943ok : ∀ s : OrbitMatrix.Shift, Good 2943 s := by decide +kernel
theorem check2928 : ∀ i, 2928 ≤ i → i < 2944 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2928ok) (singleton row2929ok)) (joinRanges (singleton row2930ok) (singleton row2931ok))) (joinRanges (joinRanges (singleton row2932ok) (singleton row2933ok)) (joinRanges (singleton row2934ok) (singleton row2935ok)))) (joinRanges (joinRanges (joinRanges (singleton row2936ok) (singleton row2937ok)) (joinRanges (singleton row2938ok) (singleton row2939ok))) (joinRanges (joinRanges (singleton row2940ok) (singleton row2941ok)) (joinRanges (singleton row2942ok) (singleton row2943ok)))))
end Folkman.Solution.RoundTwo.Record
