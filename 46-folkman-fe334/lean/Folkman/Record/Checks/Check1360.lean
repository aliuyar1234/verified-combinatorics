import Folkman.Record.Checks.Check1264
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1360ok : ∀ s : OrbitMatrix.Shift, Good 1360 s := by decide +kernel
private theorem row1361ok : ∀ s : OrbitMatrix.Shift, Good 1361 s := by decide +kernel
private theorem row1362ok : ∀ s : OrbitMatrix.Shift, Good 1362 s := by decide +kernel
private theorem row1363ok : ∀ s : OrbitMatrix.Shift, Good 1363 s := by decide +kernel
private theorem row1364ok : ∀ s : OrbitMatrix.Shift, Good 1364 s := by decide +kernel
private theorem row1365ok : ∀ s : OrbitMatrix.Shift, Good 1365 s := by decide +kernel
private theorem row1366ok : ∀ s : OrbitMatrix.Shift, Good 1366 s := by decide +kernel
private theorem row1367ok : ∀ s : OrbitMatrix.Shift, Good 1367 s := by decide +kernel
private theorem row1368ok : ∀ s : OrbitMatrix.Shift, Good 1368 s := by decide +kernel
private theorem row1369ok : ∀ s : OrbitMatrix.Shift, Good 1369 s := by decide +kernel
private theorem row1370ok : ∀ s : OrbitMatrix.Shift, Good 1370 s := by decide +kernel
private theorem row1371ok : ∀ s : OrbitMatrix.Shift, Good 1371 s := by decide +kernel
private theorem row1372ok : ∀ s : OrbitMatrix.Shift, Good 1372 s := by decide +kernel
private theorem row1373ok : ∀ s : OrbitMatrix.Shift, Good 1373 s := by decide +kernel
private theorem row1374ok : ∀ s : OrbitMatrix.Shift, Good 1374 s := by decide +kernel
private theorem row1375ok : ∀ s : OrbitMatrix.Shift, Good 1375 s := by decide +kernel
theorem check1360 : ∀ i, 1360 ≤ i → i < 1376 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1360ok) (singleton row1361ok)) (joinRanges (singleton row1362ok) (singleton row1363ok))) (joinRanges (joinRanges (singleton row1364ok) (singleton row1365ok)) (joinRanges (singleton row1366ok) (singleton row1367ok)))) (joinRanges (joinRanges (joinRanges (singleton row1368ok) (singleton row1369ok)) (joinRanges (singleton row1370ok) (singleton row1371ok))) (joinRanges (joinRanges (singleton row1372ok) (singleton row1373ok)) (joinRanges (singleton row1374ok) (singleton row1375ok)))))
end Folkman.Solution.RoundTwo.Record
