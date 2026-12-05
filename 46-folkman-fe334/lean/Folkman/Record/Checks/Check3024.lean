import Folkman.Record.Checks.Check2928
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3024ok : ∀ s : OrbitMatrix.Shift, Good 3024 s := by decide +kernel
private theorem row3025ok : ∀ s : OrbitMatrix.Shift, Good 3025 s := by decide +kernel
private theorem row3026ok : ∀ s : OrbitMatrix.Shift, Good 3026 s := by decide +kernel
private theorem row3027ok : ∀ s : OrbitMatrix.Shift, Good 3027 s := by decide +kernel
private theorem row3028ok : ∀ s : OrbitMatrix.Shift, Good 3028 s := by decide +kernel
private theorem row3029ok : ∀ s : OrbitMatrix.Shift, Good 3029 s := by decide +kernel
private theorem row3030ok : ∀ s : OrbitMatrix.Shift, Good 3030 s := by decide +kernel
private theorem row3031ok : ∀ s : OrbitMatrix.Shift, Good 3031 s := by decide +kernel
private theorem row3032ok : ∀ s : OrbitMatrix.Shift, Good 3032 s := by decide +kernel
private theorem row3033ok : ∀ s : OrbitMatrix.Shift, Good 3033 s := by decide +kernel
private theorem row3034ok : ∀ s : OrbitMatrix.Shift, Good 3034 s := by decide +kernel
private theorem row3035ok : ∀ s : OrbitMatrix.Shift, Good 3035 s := by decide +kernel
private theorem row3036ok : ∀ s : OrbitMatrix.Shift, Good 3036 s := by decide +kernel
private theorem row3037ok : ∀ s : OrbitMatrix.Shift, Good 3037 s := by decide +kernel
private theorem row3038ok : ∀ s : OrbitMatrix.Shift, Good 3038 s := by decide +kernel
private theorem row3039ok : ∀ s : OrbitMatrix.Shift, Good 3039 s := by decide +kernel
theorem check3024 : ∀ i, 3024 ≤ i → i < 3040 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3024ok) (singleton row3025ok)) (joinRanges (singleton row3026ok) (singleton row3027ok))) (joinRanges (joinRanges (singleton row3028ok) (singleton row3029ok)) (joinRanges (singleton row3030ok) (singleton row3031ok)))) (joinRanges (joinRanges (joinRanges (singleton row3032ok) (singleton row3033ok)) (joinRanges (singleton row3034ok) (singleton row3035ok))) (joinRanges (joinRanges (singleton row3036ok) (singleton row3037ok)) (joinRanges (singleton row3038ok) (singleton row3039ok)))))
end Folkman.Solution.RoundTwo.Record
