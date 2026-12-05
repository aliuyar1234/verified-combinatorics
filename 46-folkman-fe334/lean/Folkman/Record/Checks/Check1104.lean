import Folkman.Record.Checks.Check1008
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1104ok : ∀ s : OrbitMatrix.Shift, Good 1104 s := by decide +kernel
private theorem row1105ok : ∀ s : OrbitMatrix.Shift, Good 1105 s := by decide +kernel
private theorem row1106ok : ∀ s : OrbitMatrix.Shift, Good 1106 s := by decide +kernel
private theorem row1107ok : ∀ s : OrbitMatrix.Shift, Good 1107 s := by decide +kernel
private theorem row1108ok : ∀ s : OrbitMatrix.Shift, Good 1108 s := by decide +kernel
private theorem row1109ok : ∀ s : OrbitMatrix.Shift, Good 1109 s := by decide +kernel
private theorem row1110ok : ∀ s : OrbitMatrix.Shift, Good 1110 s := by decide +kernel
private theorem row1111ok : ∀ s : OrbitMatrix.Shift, Good 1111 s := by decide +kernel
private theorem row1112ok : ∀ s : OrbitMatrix.Shift, Good 1112 s := by decide +kernel
private theorem row1113ok : ∀ s : OrbitMatrix.Shift, Good 1113 s := by decide +kernel
private theorem row1114ok : ∀ s : OrbitMatrix.Shift, Good 1114 s := by decide +kernel
private theorem row1115ok : ∀ s : OrbitMatrix.Shift, Good 1115 s := by decide +kernel
private theorem row1116ok : ∀ s : OrbitMatrix.Shift, Good 1116 s := by decide +kernel
private theorem row1117ok : ∀ s : OrbitMatrix.Shift, Good 1117 s := by decide +kernel
private theorem row1118ok : ∀ s : OrbitMatrix.Shift, Good 1118 s := by decide +kernel
private theorem row1119ok : ∀ s : OrbitMatrix.Shift, Good 1119 s := by decide +kernel
theorem check1104 : ∀ i, 1104 ≤ i → i < 1120 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1104ok) (singleton row1105ok)) (joinRanges (singleton row1106ok) (singleton row1107ok))) (joinRanges (joinRanges (singleton row1108ok) (singleton row1109ok)) (joinRanges (singleton row1110ok) (singleton row1111ok)))) (joinRanges (joinRanges (joinRanges (singleton row1112ok) (singleton row1113ok)) (joinRanges (singleton row1114ok) (singleton row1115ok))) (joinRanges (joinRanges (singleton row1116ok) (singleton row1117ok)) (joinRanges (singleton row1118ok) (singleton row1119ok)))))
end Folkman.Solution.RoundTwo.Record
