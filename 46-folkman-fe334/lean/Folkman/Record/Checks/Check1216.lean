import Folkman.Record.Checks.Check1120
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1216ok : ∀ s : OrbitMatrix.Shift, Good 1216 s := by decide +kernel
private theorem row1217ok : ∀ s : OrbitMatrix.Shift, Good 1217 s := by decide +kernel
private theorem row1218ok : ∀ s : OrbitMatrix.Shift, Good 1218 s := by decide +kernel
private theorem row1219ok : ∀ s : OrbitMatrix.Shift, Good 1219 s := by decide +kernel
private theorem row1220ok : ∀ s : OrbitMatrix.Shift, Good 1220 s := by decide +kernel
private theorem row1221ok : ∀ s : OrbitMatrix.Shift, Good 1221 s := by decide +kernel
private theorem row1222ok : ∀ s : OrbitMatrix.Shift, Good 1222 s := by decide +kernel
private theorem row1223ok : ∀ s : OrbitMatrix.Shift, Good 1223 s := by decide +kernel
private theorem row1224ok : ∀ s : OrbitMatrix.Shift, Good 1224 s := by decide +kernel
private theorem row1225ok : ∀ s : OrbitMatrix.Shift, Good 1225 s := by decide +kernel
private theorem row1226ok : ∀ s : OrbitMatrix.Shift, Good 1226 s := by decide +kernel
private theorem row1227ok : ∀ s : OrbitMatrix.Shift, Good 1227 s := by decide +kernel
private theorem row1228ok : ∀ s : OrbitMatrix.Shift, Good 1228 s := by decide +kernel
private theorem row1229ok : ∀ s : OrbitMatrix.Shift, Good 1229 s := by decide +kernel
private theorem row1230ok : ∀ s : OrbitMatrix.Shift, Good 1230 s := by decide +kernel
private theorem row1231ok : ∀ s : OrbitMatrix.Shift, Good 1231 s := by decide +kernel
theorem check1216 : ∀ i, 1216 ≤ i → i < 1232 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1216ok) (singleton row1217ok)) (joinRanges (singleton row1218ok) (singleton row1219ok))) (joinRanges (joinRanges (singleton row1220ok) (singleton row1221ok)) (joinRanges (singleton row1222ok) (singleton row1223ok)))) (joinRanges (joinRanges (joinRanges (singleton row1224ok) (singleton row1225ok)) (joinRanges (singleton row1226ok) (singleton row1227ok))) (joinRanges (joinRanges (singleton row1228ok) (singleton row1229ok)) (joinRanges (singleton row1230ok) (singleton row1231ok)))))
end Folkman.Solution.RoundTwo.Record
