import Folkman.Record.Checks.Check3104
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3200ok : ∀ s : OrbitMatrix.Shift, Good 3200 s := by decide +kernel
private theorem row3201ok : ∀ s : OrbitMatrix.Shift, Good 3201 s := by decide +kernel
private theorem row3202ok : ∀ s : OrbitMatrix.Shift, Good 3202 s := by decide +kernel
private theorem row3203ok : ∀ s : OrbitMatrix.Shift, Good 3203 s := by decide +kernel
private theorem row3204ok : ∀ s : OrbitMatrix.Shift, Good 3204 s := by decide +kernel
private theorem row3205ok : ∀ s : OrbitMatrix.Shift, Good 3205 s := by decide +kernel
private theorem row3206ok : ∀ s : OrbitMatrix.Shift, Good 3206 s := by decide +kernel
private theorem row3207ok : ∀ s : OrbitMatrix.Shift, Good 3207 s := by decide +kernel
private theorem row3208ok : ∀ s : OrbitMatrix.Shift, Good 3208 s := by decide +kernel
private theorem row3209ok : ∀ s : OrbitMatrix.Shift, Good 3209 s := by decide +kernel
private theorem row3210ok : ∀ s : OrbitMatrix.Shift, Good 3210 s := by decide +kernel
private theorem row3211ok : ∀ s : OrbitMatrix.Shift, Good 3211 s := by decide +kernel
private theorem row3212ok : ∀ s : OrbitMatrix.Shift, Good 3212 s := by decide +kernel
private theorem row3213ok : ∀ s : OrbitMatrix.Shift, Good 3213 s := by decide +kernel
private theorem row3214ok : ∀ s : OrbitMatrix.Shift, Good 3214 s := by decide +kernel
private theorem row3215ok : ∀ s : OrbitMatrix.Shift, Good 3215 s := by decide +kernel
theorem check3200 : ∀ i, 3200 ≤ i → i < 3216 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3200ok) (singleton row3201ok)) (joinRanges (singleton row3202ok) (singleton row3203ok))) (joinRanges (joinRanges (singleton row3204ok) (singleton row3205ok)) (joinRanges (singleton row3206ok) (singleton row3207ok)))) (joinRanges (joinRanges (joinRanges (singleton row3208ok) (singleton row3209ok)) (joinRanges (singleton row3210ok) (singleton row3211ok))) (joinRanges (joinRanges (singleton row3212ok) (singleton row3213ok)) (joinRanges (singleton row3214ok) (singleton row3215ok)))))
end Folkman.Solution.RoundTwo.Record
