import Folkman.Record.Checks.Check3072
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3168ok : ∀ s : OrbitMatrix.Shift, Good 3168 s := by decide +kernel
private theorem row3169ok : ∀ s : OrbitMatrix.Shift, Good 3169 s := by decide +kernel
private theorem row3170ok : ∀ s : OrbitMatrix.Shift, Good 3170 s := by decide +kernel
private theorem row3171ok : ∀ s : OrbitMatrix.Shift, Good 3171 s := by decide +kernel
private theorem row3172ok : ∀ s : OrbitMatrix.Shift, Good 3172 s := by decide +kernel
private theorem row3173ok : ∀ s : OrbitMatrix.Shift, Good 3173 s := by decide +kernel
private theorem row3174ok : ∀ s : OrbitMatrix.Shift, Good 3174 s := by decide +kernel
private theorem row3175ok : ∀ s : OrbitMatrix.Shift, Good 3175 s := by decide +kernel
private theorem row3176ok : ∀ s : OrbitMatrix.Shift, Good 3176 s := by decide +kernel
private theorem row3177ok : ∀ s : OrbitMatrix.Shift, Good 3177 s := by decide +kernel
private theorem row3178ok : ∀ s : OrbitMatrix.Shift, Good 3178 s := by decide +kernel
private theorem row3179ok : ∀ s : OrbitMatrix.Shift, Good 3179 s := by decide +kernel
private theorem row3180ok : ∀ s : OrbitMatrix.Shift, Good 3180 s := by decide +kernel
private theorem row3181ok : ∀ s : OrbitMatrix.Shift, Good 3181 s := by decide +kernel
private theorem row3182ok : ∀ s : OrbitMatrix.Shift, Good 3182 s := by decide +kernel
private theorem row3183ok : ∀ s : OrbitMatrix.Shift, Good 3183 s := by decide +kernel
theorem check3168 : ∀ i, 3168 ≤ i → i < 3184 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3168ok) (singleton row3169ok)) (joinRanges (singleton row3170ok) (singleton row3171ok))) (joinRanges (joinRanges (singleton row3172ok) (singleton row3173ok)) (joinRanges (singleton row3174ok) (singleton row3175ok)))) (joinRanges (joinRanges (joinRanges (singleton row3176ok) (singleton row3177ok)) (joinRanges (singleton row3178ok) (singleton row3179ok))) (joinRanges (joinRanges (singleton row3180ok) (singleton row3181ok)) (joinRanges (singleton row3182ok) (singleton row3183ok)))))
end Folkman.Solution.RoundTwo.Record
