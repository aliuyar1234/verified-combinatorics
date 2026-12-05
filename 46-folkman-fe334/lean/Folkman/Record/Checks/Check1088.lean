import Folkman.Record.Checks.Check0992
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1088ok : ∀ s : OrbitMatrix.Shift, Good 1088 s := by decide +kernel
private theorem row1089ok : ∀ s : OrbitMatrix.Shift, Good 1089 s := by decide +kernel
private theorem row1090ok : ∀ s : OrbitMatrix.Shift, Good 1090 s := by decide +kernel
private theorem row1091ok : ∀ s : OrbitMatrix.Shift, Good 1091 s := by decide +kernel
private theorem row1092ok : ∀ s : OrbitMatrix.Shift, Good 1092 s := by decide +kernel
private theorem row1093ok : ∀ s : OrbitMatrix.Shift, Good 1093 s := by decide +kernel
private theorem row1094ok : ∀ s : OrbitMatrix.Shift, Good 1094 s := by decide +kernel
private theorem row1095ok : ∀ s : OrbitMatrix.Shift, Good 1095 s := by decide +kernel
private theorem row1096ok : ∀ s : OrbitMatrix.Shift, Good 1096 s := by decide +kernel
private theorem row1097ok : ∀ s : OrbitMatrix.Shift, Good 1097 s := by decide +kernel
private theorem row1098ok : ∀ s : OrbitMatrix.Shift, Good 1098 s := by decide +kernel
private theorem row1099ok : ∀ s : OrbitMatrix.Shift, Good 1099 s := by decide +kernel
private theorem row1100ok : ∀ s : OrbitMatrix.Shift, Good 1100 s := by decide +kernel
private theorem row1101ok : ∀ s : OrbitMatrix.Shift, Good 1101 s := by decide +kernel
private theorem row1102ok : ∀ s : OrbitMatrix.Shift, Good 1102 s := by decide +kernel
private theorem row1103ok : ∀ s : OrbitMatrix.Shift, Good 1103 s := by decide +kernel
theorem check1088 : ∀ i, 1088 ≤ i → i < 1104 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1088ok) (singleton row1089ok)) (joinRanges (singleton row1090ok) (singleton row1091ok))) (joinRanges (joinRanges (singleton row1092ok) (singleton row1093ok)) (joinRanges (singleton row1094ok) (singleton row1095ok)))) (joinRanges (joinRanges (joinRanges (singleton row1096ok) (singleton row1097ok)) (joinRanges (singleton row1098ok) (singleton row1099ok))) (joinRanges (joinRanges (singleton row1100ok) (singleton row1101ok)) (joinRanges (singleton row1102ok) (singleton row1103ok)))))
end Folkman.Solution.RoundTwo.Record
