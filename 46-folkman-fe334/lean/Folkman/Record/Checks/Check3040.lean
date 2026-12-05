import Folkman.Record.Checks.Check2944
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3040ok : ∀ s : OrbitMatrix.Shift, Good 3040 s := by decide +kernel
private theorem row3041ok : ∀ s : OrbitMatrix.Shift, Good 3041 s := by decide +kernel
private theorem row3042ok : ∀ s : OrbitMatrix.Shift, Good 3042 s := by decide +kernel
private theorem row3043ok : ∀ s : OrbitMatrix.Shift, Good 3043 s := by decide +kernel
private theorem row3044ok : ∀ s : OrbitMatrix.Shift, Good 3044 s := by decide +kernel
private theorem row3045ok : ∀ s : OrbitMatrix.Shift, Good 3045 s := by decide +kernel
private theorem row3046ok : ∀ s : OrbitMatrix.Shift, Good 3046 s := by decide +kernel
private theorem row3047ok : ∀ s : OrbitMatrix.Shift, Good 3047 s := by decide +kernel
private theorem row3048ok : ∀ s : OrbitMatrix.Shift, Good 3048 s := by decide +kernel
private theorem row3049ok : ∀ s : OrbitMatrix.Shift, Good 3049 s := by decide +kernel
private theorem row3050ok : ∀ s : OrbitMatrix.Shift, Good 3050 s := by decide +kernel
private theorem row3051ok : ∀ s : OrbitMatrix.Shift, Good 3051 s := by decide +kernel
private theorem row3052ok : ∀ s : OrbitMatrix.Shift, Good 3052 s := by decide +kernel
private theorem row3053ok : ∀ s : OrbitMatrix.Shift, Good 3053 s := by decide +kernel
private theorem row3054ok : ∀ s : OrbitMatrix.Shift, Good 3054 s := by decide +kernel
private theorem row3055ok : ∀ s : OrbitMatrix.Shift, Good 3055 s := by decide +kernel
theorem check3040 : ∀ i, 3040 ≤ i → i < 3056 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3040ok) (singleton row3041ok)) (joinRanges (singleton row3042ok) (singleton row3043ok))) (joinRanges (joinRanges (singleton row3044ok) (singleton row3045ok)) (joinRanges (singleton row3046ok) (singleton row3047ok)))) (joinRanges (joinRanges (joinRanges (singleton row3048ok) (singleton row3049ok)) (joinRanges (singleton row3050ok) (singleton row3051ok))) (joinRanges (joinRanges (singleton row3052ok) (singleton row3053ok)) (joinRanges (singleton row3054ok) (singleton row3055ok)))))
end Folkman.Solution.RoundTwo.Record
