import Folkman.Record.Checks.Check3024
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3120ok : ∀ s : OrbitMatrix.Shift, Good 3120 s := by decide +kernel
private theorem row3121ok : ∀ s : OrbitMatrix.Shift, Good 3121 s := by decide +kernel
private theorem row3122ok : ∀ s : OrbitMatrix.Shift, Good 3122 s := by decide +kernel
private theorem row3123ok : ∀ s : OrbitMatrix.Shift, Good 3123 s := by decide +kernel
private theorem row3124ok : ∀ s : OrbitMatrix.Shift, Good 3124 s := by decide +kernel
private theorem row3125ok : ∀ s : OrbitMatrix.Shift, Good 3125 s := by decide +kernel
private theorem row3126ok : ∀ s : OrbitMatrix.Shift, Good 3126 s := by decide +kernel
private theorem row3127ok : ∀ s : OrbitMatrix.Shift, Good 3127 s := by decide +kernel
private theorem row3128ok : ∀ s : OrbitMatrix.Shift, Good 3128 s := by decide +kernel
private theorem row3129ok : ∀ s : OrbitMatrix.Shift, Good 3129 s := by decide +kernel
private theorem row3130ok : ∀ s : OrbitMatrix.Shift, Good 3130 s := by decide +kernel
private theorem row3131ok : ∀ s : OrbitMatrix.Shift, Good 3131 s := by decide +kernel
private theorem row3132ok : ∀ s : OrbitMatrix.Shift, Good 3132 s := by decide +kernel
private theorem row3133ok : ∀ s : OrbitMatrix.Shift, Good 3133 s := by decide +kernel
private theorem row3134ok : ∀ s : OrbitMatrix.Shift, Good 3134 s := by decide +kernel
private theorem row3135ok : ∀ s : OrbitMatrix.Shift, Good 3135 s := by decide +kernel
theorem check3120 : ∀ i, 3120 ≤ i → i < 3136 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3120ok) (singleton row3121ok)) (joinRanges (singleton row3122ok) (singleton row3123ok))) (joinRanges (joinRanges (singleton row3124ok) (singleton row3125ok)) (joinRanges (singleton row3126ok) (singleton row3127ok)))) (joinRanges (joinRanges (joinRanges (singleton row3128ok) (singleton row3129ok)) (joinRanges (singleton row3130ok) (singleton row3131ok))) (joinRanges (joinRanges (singleton row3132ok) (singleton row3133ok)) (joinRanges (singleton row3134ok) (singleton row3135ok)))))
end Folkman.Solution.RoundTwo.Record
