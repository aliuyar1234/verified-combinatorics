import Folkman.Record.Checks.Check1168
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1264ok : ∀ s : OrbitMatrix.Shift, Good 1264 s := by decide +kernel
private theorem row1265ok : ∀ s : OrbitMatrix.Shift, Good 1265 s := by decide +kernel
private theorem row1266ok : ∀ s : OrbitMatrix.Shift, Good 1266 s := by decide +kernel
private theorem row1267ok : ∀ s : OrbitMatrix.Shift, Good 1267 s := by decide +kernel
private theorem row1268ok : ∀ s : OrbitMatrix.Shift, Good 1268 s := by decide +kernel
private theorem row1269ok : ∀ s : OrbitMatrix.Shift, Good 1269 s := by decide +kernel
private theorem row1270ok : ∀ s : OrbitMatrix.Shift, Good 1270 s := by decide +kernel
private theorem row1271ok : ∀ s : OrbitMatrix.Shift, Good 1271 s := by decide +kernel
private theorem row1272ok : ∀ s : OrbitMatrix.Shift, Good 1272 s := by decide +kernel
private theorem row1273ok : ∀ s : OrbitMatrix.Shift, Good 1273 s := by decide +kernel
private theorem row1274ok : ∀ s : OrbitMatrix.Shift, Good 1274 s := by decide +kernel
private theorem row1275ok : ∀ s : OrbitMatrix.Shift, Good 1275 s := by decide +kernel
private theorem row1276ok : ∀ s : OrbitMatrix.Shift, Good 1276 s := by decide +kernel
private theorem row1277ok : ∀ s : OrbitMatrix.Shift, Good 1277 s := by decide +kernel
private theorem row1278ok : ∀ s : OrbitMatrix.Shift, Good 1278 s := by decide +kernel
private theorem row1279ok : ∀ s : OrbitMatrix.Shift, Good 1279 s := by decide +kernel
theorem check1264 : ∀ i, 1264 ≤ i → i < 1280 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1264ok) (singleton row1265ok)) (joinRanges (singleton row1266ok) (singleton row1267ok))) (joinRanges (joinRanges (singleton row1268ok) (singleton row1269ok)) (joinRanges (singleton row1270ok) (singleton row1271ok)))) (joinRanges (joinRanges (joinRanges (singleton row1272ok) (singleton row1273ok)) (joinRanges (singleton row1274ok) (singleton row1275ok))) (joinRanges (joinRanges (singleton row1276ok) (singleton row1277ok)) (joinRanges (singleton row1278ok) (singleton row1279ok)))))
end Folkman.Solution.RoundTwo.Record
