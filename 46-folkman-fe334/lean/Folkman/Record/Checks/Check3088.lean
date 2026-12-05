import Folkman.Record.Checks.Check2992
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3088ok : ∀ s : OrbitMatrix.Shift, Good 3088 s := by decide +kernel
private theorem row3089ok : ∀ s : OrbitMatrix.Shift, Good 3089 s := by decide +kernel
private theorem row3090ok : ∀ s : OrbitMatrix.Shift, Good 3090 s := by decide +kernel
private theorem row3091ok : ∀ s : OrbitMatrix.Shift, Good 3091 s := by decide +kernel
private theorem row3092ok : ∀ s : OrbitMatrix.Shift, Good 3092 s := by decide +kernel
private theorem row3093ok : ∀ s : OrbitMatrix.Shift, Good 3093 s := by decide +kernel
private theorem row3094ok : ∀ s : OrbitMatrix.Shift, Good 3094 s := by decide +kernel
private theorem row3095ok : ∀ s : OrbitMatrix.Shift, Good 3095 s := by decide +kernel
private theorem row3096ok : ∀ s : OrbitMatrix.Shift, Good 3096 s := by decide +kernel
private theorem row3097ok : ∀ s : OrbitMatrix.Shift, Good 3097 s := by decide +kernel
private theorem row3098ok : ∀ s : OrbitMatrix.Shift, Good 3098 s := by decide +kernel
private theorem row3099ok : ∀ s : OrbitMatrix.Shift, Good 3099 s := by decide +kernel
private theorem row3100ok : ∀ s : OrbitMatrix.Shift, Good 3100 s := by decide +kernel
private theorem row3101ok : ∀ s : OrbitMatrix.Shift, Good 3101 s := by decide +kernel
private theorem row3102ok : ∀ s : OrbitMatrix.Shift, Good 3102 s := by decide +kernel
private theorem row3103ok : ∀ s : OrbitMatrix.Shift, Good 3103 s := by decide +kernel
theorem check3088 : ∀ i, 3088 ≤ i → i < 3104 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3088ok) (singleton row3089ok)) (joinRanges (singleton row3090ok) (singleton row3091ok))) (joinRanges (joinRanges (singleton row3092ok) (singleton row3093ok)) (joinRanges (singleton row3094ok) (singleton row3095ok)))) (joinRanges (joinRanges (joinRanges (singleton row3096ok) (singleton row3097ok)) (joinRanges (singleton row3098ok) (singleton row3099ok))) (joinRanges (joinRanges (singleton row3100ok) (singleton row3101ok)) (joinRanges (singleton row3102ok) (singleton row3103ok)))))
end Folkman.Solution.RoundTwo.Record
