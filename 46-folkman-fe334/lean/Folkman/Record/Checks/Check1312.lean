import Folkman.Record.Checks.Check1216
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1312ok : ∀ s : OrbitMatrix.Shift, Good 1312 s := by decide +kernel
private theorem row1313ok : ∀ s : OrbitMatrix.Shift, Good 1313 s := by decide +kernel
private theorem row1314ok : ∀ s : OrbitMatrix.Shift, Good 1314 s := by decide +kernel
private theorem row1315ok : ∀ s : OrbitMatrix.Shift, Good 1315 s := by decide +kernel
private theorem row1316ok : ∀ s : OrbitMatrix.Shift, Good 1316 s := by decide +kernel
private theorem row1317ok : ∀ s : OrbitMatrix.Shift, Good 1317 s := by decide +kernel
private theorem row1318ok : ∀ s : OrbitMatrix.Shift, Good 1318 s := by decide +kernel
private theorem row1319ok : ∀ s : OrbitMatrix.Shift, Good 1319 s := by decide +kernel
private theorem row1320ok : ∀ s : OrbitMatrix.Shift, Good 1320 s := by decide +kernel
private theorem row1321ok : ∀ s : OrbitMatrix.Shift, Good 1321 s := by decide +kernel
private theorem row1322ok : ∀ s : OrbitMatrix.Shift, Good 1322 s := by decide +kernel
private theorem row1323ok : ∀ s : OrbitMatrix.Shift, Good 1323 s := by decide +kernel
private theorem row1324ok : ∀ s : OrbitMatrix.Shift, Good 1324 s := by decide +kernel
private theorem row1325ok : ∀ s : OrbitMatrix.Shift, Good 1325 s := by decide +kernel
private theorem row1326ok : ∀ s : OrbitMatrix.Shift, Good 1326 s := by decide +kernel
private theorem row1327ok : ∀ s : OrbitMatrix.Shift, Good 1327 s := by decide +kernel
theorem check1312 : ∀ i, 1312 ≤ i → i < 1328 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1312ok) (singleton row1313ok)) (joinRanges (singleton row1314ok) (singleton row1315ok))) (joinRanges (joinRanges (singleton row1316ok) (singleton row1317ok)) (joinRanges (singleton row1318ok) (singleton row1319ok)))) (joinRanges (joinRanges (joinRanges (singleton row1320ok) (singleton row1321ok)) (joinRanges (singleton row1322ok) (singleton row1323ok))) (joinRanges (joinRanges (singleton row1324ok) (singleton row1325ok)) (joinRanges (singleton row1326ok) (singleton row1327ok)))))
end Folkman.Solution.RoundTwo.Record
