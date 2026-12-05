import Folkman.Record.Checks.Check1024
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1120ok : ∀ s : OrbitMatrix.Shift, Good 1120 s := by decide +kernel
private theorem row1121ok : ∀ s : OrbitMatrix.Shift, Good 1121 s := by decide +kernel
private theorem row1122ok : ∀ s : OrbitMatrix.Shift, Good 1122 s := by decide +kernel
private theorem row1123ok : ∀ s : OrbitMatrix.Shift, Good 1123 s := by decide +kernel
private theorem row1124ok : ∀ s : OrbitMatrix.Shift, Good 1124 s := by decide +kernel
private theorem row1125ok : ∀ s : OrbitMatrix.Shift, Good 1125 s := by decide +kernel
private theorem row1126ok : ∀ s : OrbitMatrix.Shift, Good 1126 s := by decide +kernel
private theorem row1127ok : ∀ s : OrbitMatrix.Shift, Good 1127 s := by decide +kernel
private theorem row1128ok : ∀ s : OrbitMatrix.Shift, Good 1128 s := by decide +kernel
private theorem row1129ok : ∀ s : OrbitMatrix.Shift, Good 1129 s := by decide +kernel
private theorem row1130ok : ∀ s : OrbitMatrix.Shift, Good 1130 s := by decide +kernel
private theorem row1131ok : ∀ s : OrbitMatrix.Shift, Good 1131 s := by decide +kernel
private theorem row1132ok : ∀ s : OrbitMatrix.Shift, Good 1132 s := by decide +kernel
private theorem row1133ok : ∀ s : OrbitMatrix.Shift, Good 1133 s := by decide +kernel
private theorem row1134ok : ∀ s : OrbitMatrix.Shift, Good 1134 s := by decide +kernel
private theorem row1135ok : ∀ s : OrbitMatrix.Shift, Good 1135 s := by decide +kernel
theorem check1120 : ∀ i, 1120 ≤ i → i < 1136 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1120ok) (singleton row1121ok)) (joinRanges (singleton row1122ok) (singleton row1123ok))) (joinRanges (joinRanges (singleton row1124ok) (singleton row1125ok)) (joinRanges (singleton row1126ok) (singleton row1127ok)))) (joinRanges (joinRanges (joinRanges (singleton row1128ok) (singleton row1129ok)) (joinRanges (singleton row1130ok) (singleton row1131ok))) (joinRanges (joinRanges (singleton row1132ok) (singleton row1133ok)) (joinRanges (singleton row1134ok) (singleton row1135ok)))))
end Folkman.Solution.RoundTwo.Record
