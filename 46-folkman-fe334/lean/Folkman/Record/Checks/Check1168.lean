import Folkman.Record.Checks.Check1072
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1168ok : ∀ s : OrbitMatrix.Shift, Good 1168 s := by decide +kernel
private theorem row1169ok : ∀ s : OrbitMatrix.Shift, Good 1169 s := by decide +kernel
private theorem row1170ok : ∀ s : OrbitMatrix.Shift, Good 1170 s := by decide +kernel
private theorem row1171ok : ∀ s : OrbitMatrix.Shift, Good 1171 s := by decide +kernel
private theorem row1172ok : ∀ s : OrbitMatrix.Shift, Good 1172 s := by decide +kernel
private theorem row1173ok : ∀ s : OrbitMatrix.Shift, Good 1173 s := by decide +kernel
private theorem row1174ok : ∀ s : OrbitMatrix.Shift, Good 1174 s := by decide +kernel
private theorem row1175ok : ∀ s : OrbitMatrix.Shift, Good 1175 s := by decide +kernel
private theorem row1176ok : ∀ s : OrbitMatrix.Shift, Good 1176 s := by decide +kernel
private theorem row1177ok : ∀ s : OrbitMatrix.Shift, Good 1177 s := by decide +kernel
private theorem row1178ok : ∀ s : OrbitMatrix.Shift, Good 1178 s := by decide +kernel
private theorem row1179ok : ∀ s : OrbitMatrix.Shift, Good 1179 s := by decide +kernel
private theorem row1180ok : ∀ s : OrbitMatrix.Shift, Good 1180 s := by decide +kernel
private theorem row1181ok : ∀ s : OrbitMatrix.Shift, Good 1181 s := by decide +kernel
private theorem row1182ok : ∀ s : OrbitMatrix.Shift, Good 1182 s := by decide +kernel
private theorem row1183ok : ∀ s : OrbitMatrix.Shift, Good 1183 s := by decide +kernel
theorem check1168 : ∀ i, 1168 ≤ i → i < 1184 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1168ok) (singleton row1169ok)) (joinRanges (singleton row1170ok) (singleton row1171ok))) (joinRanges (joinRanges (singleton row1172ok) (singleton row1173ok)) (joinRanges (singleton row1174ok) (singleton row1175ok)))) (joinRanges (joinRanges (joinRanges (singleton row1176ok) (singleton row1177ok)) (joinRanges (singleton row1178ok) (singleton row1179ok))) (joinRanges (joinRanges (singleton row1180ok) (singleton row1181ok)) (joinRanges (singleton row1182ok) (singleton row1183ok)))))
end Folkman.Solution.RoundTwo.Record
