import Folkman.Record.Checks.Check1184
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1280ok : ∀ s : OrbitMatrix.Shift, Good 1280 s := by decide +kernel
private theorem row1281ok : ∀ s : OrbitMatrix.Shift, Good 1281 s := by decide +kernel
private theorem row1282ok : ∀ s : OrbitMatrix.Shift, Good 1282 s := by decide +kernel
private theorem row1283ok : ∀ s : OrbitMatrix.Shift, Good 1283 s := by decide +kernel
private theorem row1284ok : ∀ s : OrbitMatrix.Shift, Good 1284 s := by decide +kernel
private theorem row1285ok : ∀ s : OrbitMatrix.Shift, Good 1285 s := by decide +kernel
private theorem row1286ok : ∀ s : OrbitMatrix.Shift, Good 1286 s := by decide +kernel
private theorem row1287ok : ∀ s : OrbitMatrix.Shift, Good 1287 s := by decide +kernel
private theorem row1288ok : ∀ s : OrbitMatrix.Shift, Good 1288 s := by decide +kernel
private theorem row1289ok : ∀ s : OrbitMatrix.Shift, Good 1289 s := by decide +kernel
private theorem row1290ok : ∀ s : OrbitMatrix.Shift, Good 1290 s := by decide +kernel
private theorem row1291ok : ∀ s : OrbitMatrix.Shift, Good 1291 s := by decide +kernel
private theorem row1292ok : ∀ s : OrbitMatrix.Shift, Good 1292 s := by decide +kernel
private theorem row1293ok : ∀ s : OrbitMatrix.Shift, Good 1293 s := by decide +kernel
private theorem row1294ok : ∀ s : OrbitMatrix.Shift, Good 1294 s := by decide +kernel
private theorem row1295ok : ∀ s : OrbitMatrix.Shift, Good 1295 s := by decide +kernel
theorem check1280 : ∀ i, 1280 ≤ i → i < 1296 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1280ok) (singleton row1281ok)) (joinRanges (singleton row1282ok) (singleton row1283ok))) (joinRanges (joinRanges (singleton row1284ok) (singleton row1285ok)) (joinRanges (singleton row1286ok) (singleton row1287ok)))) (joinRanges (joinRanges (joinRanges (singleton row1288ok) (singleton row1289ok)) (joinRanges (singleton row1290ok) (singleton row1291ok))) (joinRanges (joinRanges (singleton row1292ok) (singleton row1293ok)) (joinRanges (singleton row1294ok) (singleton row1295ok)))))
end Folkman.Solution.RoundTwo.Record
