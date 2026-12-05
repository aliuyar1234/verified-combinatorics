import Folkman.Record.Checks.Check3040
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3136ok : ∀ s : OrbitMatrix.Shift, Good 3136 s := by decide +kernel
private theorem row3137ok : ∀ s : OrbitMatrix.Shift, Good 3137 s := by decide +kernel
private theorem row3138ok : ∀ s : OrbitMatrix.Shift, Good 3138 s := by decide +kernel
private theorem row3139ok : ∀ s : OrbitMatrix.Shift, Good 3139 s := by decide +kernel
private theorem row3140ok : ∀ s : OrbitMatrix.Shift, Good 3140 s := by decide +kernel
private theorem row3141ok : ∀ s : OrbitMatrix.Shift, Good 3141 s := by decide +kernel
private theorem row3142ok : ∀ s : OrbitMatrix.Shift, Good 3142 s := by decide +kernel
private theorem row3143ok : ∀ s : OrbitMatrix.Shift, Good 3143 s := by decide +kernel
private theorem row3144ok : ∀ s : OrbitMatrix.Shift, Good 3144 s := by decide +kernel
private theorem row3145ok : ∀ s : OrbitMatrix.Shift, Good 3145 s := by decide +kernel
private theorem row3146ok : ∀ s : OrbitMatrix.Shift, Good 3146 s := by decide +kernel
private theorem row3147ok : ∀ s : OrbitMatrix.Shift, Good 3147 s := by decide +kernel
private theorem row3148ok : ∀ s : OrbitMatrix.Shift, Good 3148 s := by decide +kernel
private theorem row3149ok : ∀ s : OrbitMatrix.Shift, Good 3149 s := by decide +kernel
private theorem row3150ok : ∀ s : OrbitMatrix.Shift, Good 3150 s := by decide +kernel
private theorem row3151ok : ∀ s : OrbitMatrix.Shift, Good 3151 s := by decide +kernel
theorem check3136 : ∀ i, 3136 ≤ i → i < 3152 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3136ok) (singleton row3137ok)) (joinRanges (singleton row3138ok) (singleton row3139ok))) (joinRanges (joinRanges (singleton row3140ok) (singleton row3141ok)) (joinRanges (singleton row3142ok) (singleton row3143ok)))) (joinRanges (joinRanges (joinRanges (singleton row3144ok) (singleton row3145ok)) (joinRanges (singleton row3146ok) (singleton row3147ok))) (joinRanges (joinRanges (singleton row3148ok) (singleton row3149ok)) (joinRanges (singleton row3150ok) (singleton row3151ok)))))
end Folkman.Solution.RoundTwo.Record
