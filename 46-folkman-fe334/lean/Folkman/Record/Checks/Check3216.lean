import Folkman.Record.Checks.Check3120
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3216ok : ∀ s : OrbitMatrix.Shift, Good 3216 s := by decide +kernel
private theorem row3217ok : ∀ s : OrbitMatrix.Shift, Good 3217 s := by decide +kernel
private theorem row3218ok : ∀ s : OrbitMatrix.Shift, Good 3218 s := by decide +kernel
private theorem row3219ok : ∀ s : OrbitMatrix.Shift, Good 3219 s := by decide +kernel
private theorem row3220ok : ∀ s : OrbitMatrix.Shift, Good 3220 s := by decide +kernel
private theorem row3221ok : ∀ s : OrbitMatrix.Shift, Good 3221 s := by decide +kernel
private theorem row3222ok : ∀ s : OrbitMatrix.Shift, Good 3222 s := by decide +kernel
private theorem row3223ok : ∀ s : OrbitMatrix.Shift, Good 3223 s := by decide +kernel
private theorem row3224ok : ∀ s : OrbitMatrix.Shift, Good 3224 s := by decide +kernel
private theorem row3225ok : ∀ s : OrbitMatrix.Shift, Good 3225 s := by decide +kernel
private theorem row3226ok : ∀ s : OrbitMatrix.Shift, Good 3226 s := by decide +kernel
private theorem row3227ok : ∀ s : OrbitMatrix.Shift, Good 3227 s := by decide +kernel
private theorem row3228ok : ∀ s : OrbitMatrix.Shift, Good 3228 s := by decide +kernel
private theorem row3229ok : ∀ s : OrbitMatrix.Shift, Good 3229 s := by decide +kernel
private theorem row3230ok : ∀ s : OrbitMatrix.Shift, Good 3230 s := by decide +kernel
private theorem row3231ok : ∀ s : OrbitMatrix.Shift, Good 3231 s := by decide +kernel
theorem check3216 : ∀ i, 3216 ≤ i → i < 3232 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3216ok) (singleton row3217ok)) (joinRanges (singleton row3218ok) (singleton row3219ok))) (joinRanges (joinRanges (singleton row3220ok) (singleton row3221ok)) (joinRanges (singleton row3222ok) (singleton row3223ok)))) (joinRanges (joinRanges (joinRanges (singleton row3224ok) (singleton row3225ok)) (joinRanges (singleton row3226ok) (singleton row3227ok))) (joinRanges (joinRanges (singleton row3228ok) (singleton row3229ok)) (joinRanges (singleton row3230ok) (singleton row3231ok)))))
end Folkman.Solution.RoundTwo.Record
