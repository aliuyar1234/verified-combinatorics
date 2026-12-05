import Folkman.Record.Checks.Check3008
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3104ok : ∀ s : OrbitMatrix.Shift, Good 3104 s := by decide +kernel
private theorem row3105ok : ∀ s : OrbitMatrix.Shift, Good 3105 s := by decide +kernel
private theorem row3106ok : ∀ s : OrbitMatrix.Shift, Good 3106 s := by decide +kernel
private theorem row3107ok : ∀ s : OrbitMatrix.Shift, Good 3107 s := by decide +kernel
private theorem row3108ok : ∀ s : OrbitMatrix.Shift, Good 3108 s := by decide +kernel
private theorem row3109ok : ∀ s : OrbitMatrix.Shift, Good 3109 s := by decide +kernel
private theorem row3110ok : ∀ s : OrbitMatrix.Shift, Good 3110 s := by decide +kernel
private theorem row3111ok : ∀ s : OrbitMatrix.Shift, Good 3111 s := by decide +kernel
private theorem row3112ok : ∀ s : OrbitMatrix.Shift, Good 3112 s := by decide +kernel
private theorem row3113ok : ∀ s : OrbitMatrix.Shift, Good 3113 s := by decide +kernel
private theorem row3114ok : ∀ s : OrbitMatrix.Shift, Good 3114 s := by decide +kernel
private theorem row3115ok : ∀ s : OrbitMatrix.Shift, Good 3115 s := by decide +kernel
private theorem row3116ok : ∀ s : OrbitMatrix.Shift, Good 3116 s := by decide +kernel
private theorem row3117ok : ∀ s : OrbitMatrix.Shift, Good 3117 s := by decide +kernel
private theorem row3118ok : ∀ s : OrbitMatrix.Shift, Good 3118 s := by decide +kernel
private theorem row3119ok : ∀ s : OrbitMatrix.Shift, Good 3119 s := by decide +kernel
theorem check3104 : ∀ i, 3104 ≤ i → i < 3120 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3104ok) (singleton row3105ok)) (joinRanges (singleton row3106ok) (singleton row3107ok))) (joinRanges (joinRanges (singleton row3108ok) (singleton row3109ok)) (joinRanges (singleton row3110ok) (singleton row3111ok)))) (joinRanges (joinRanges (joinRanges (singleton row3112ok) (singleton row3113ok)) (joinRanges (singleton row3114ok) (singleton row3115ok))) (joinRanges (joinRanges (singleton row3116ok) (singleton row3117ok)) (joinRanges (singleton row3118ok) (singleton row3119ok)))))
end Folkman.Solution.RoundTwo.Record
