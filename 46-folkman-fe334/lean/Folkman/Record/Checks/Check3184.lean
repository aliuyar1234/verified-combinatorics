import Folkman.Record.Checks.Check3088
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3184ok : ∀ s : OrbitMatrix.Shift, Good 3184 s := by decide +kernel
private theorem row3185ok : ∀ s : OrbitMatrix.Shift, Good 3185 s := by decide +kernel
private theorem row3186ok : ∀ s : OrbitMatrix.Shift, Good 3186 s := by decide +kernel
private theorem row3187ok : ∀ s : OrbitMatrix.Shift, Good 3187 s := by decide +kernel
private theorem row3188ok : ∀ s : OrbitMatrix.Shift, Good 3188 s := by decide +kernel
private theorem row3189ok : ∀ s : OrbitMatrix.Shift, Good 3189 s := by decide +kernel
private theorem row3190ok : ∀ s : OrbitMatrix.Shift, Good 3190 s := by decide +kernel
private theorem row3191ok : ∀ s : OrbitMatrix.Shift, Good 3191 s := by decide +kernel
private theorem row3192ok : ∀ s : OrbitMatrix.Shift, Good 3192 s := by decide +kernel
private theorem row3193ok : ∀ s : OrbitMatrix.Shift, Good 3193 s := by decide +kernel
private theorem row3194ok : ∀ s : OrbitMatrix.Shift, Good 3194 s := by decide +kernel
private theorem row3195ok : ∀ s : OrbitMatrix.Shift, Good 3195 s := by decide +kernel
private theorem row3196ok : ∀ s : OrbitMatrix.Shift, Good 3196 s := by decide +kernel
private theorem row3197ok : ∀ s : OrbitMatrix.Shift, Good 3197 s := by decide +kernel
private theorem row3198ok : ∀ s : OrbitMatrix.Shift, Good 3198 s := by decide +kernel
private theorem row3199ok : ∀ s : OrbitMatrix.Shift, Good 3199 s := by decide +kernel
theorem check3184 : ∀ i, 3184 ≤ i → i < 3200 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3184ok) (singleton row3185ok)) (joinRanges (singleton row3186ok) (singleton row3187ok))) (joinRanges (joinRanges (singleton row3188ok) (singleton row3189ok)) (joinRanges (singleton row3190ok) (singleton row3191ok)))) (joinRanges (joinRanges (joinRanges (singleton row3192ok) (singleton row3193ok)) (joinRanges (singleton row3194ok) (singleton row3195ok))) (joinRanges (joinRanges (singleton row3196ok) (singleton row3197ok)) (joinRanges (singleton row3198ok) (singleton row3199ok)))))
end Folkman.Solution.RoundTwo.Record
