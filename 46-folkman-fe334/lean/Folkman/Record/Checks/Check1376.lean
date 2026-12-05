import Folkman.Record.Checks.Check1280
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1376ok : ∀ s : OrbitMatrix.Shift, Good 1376 s := by decide +kernel
private theorem row1377ok : ∀ s : OrbitMatrix.Shift, Good 1377 s := by decide +kernel
private theorem row1378ok : ∀ s : OrbitMatrix.Shift, Good 1378 s := by decide +kernel
private theorem row1379ok : ∀ s : OrbitMatrix.Shift, Good 1379 s := by decide +kernel
private theorem row1380ok : ∀ s : OrbitMatrix.Shift, Good 1380 s := by decide +kernel
private theorem row1381ok : ∀ s : OrbitMatrix.Shift, Good 1381 s := by decide +kernel
private theorem row1382ok : ∀ s : OrbitMatrix.Shift, Good 1382 s := by decide +kernel
private theorem row1383ok : ∀ s : OrbitMatrix.Shift, Good 1383 s := by decide +kernel
private theorem row1384ok : ∀ s : OrbitMatrix.Shift, Good 1384 s := by decide +kernel
private theorem row1385ok : ∀ s : OrbitMatrix.Shift, Good 1385 s := by decide +kernel
private theorem row1386ok : ∀ s : OrbitMatrix.Shift, Good 1386 s := by decide +kernel
private theorem row1387ok : ∀ s : OrbitMatrix.Shift, Good 1387 s := by decide +kernel
private theorem row1388ok : ∀ s : OrbitMatrix.Shift, Good 1388 s := by decide +kernel
private theorem row1389ok : ∀ s : OrbitMatrix.Shift, Good 1389 s := by decide +kernel
private theorem row1390ok : ∀ s : OrbitMatrix.Shift, Good 1390 s := by decide +kernel
private theorem row1391ok : ∀ s : OrbitMatrix.Shift, Good 1391 s := by decide +kernel
theorem check1376 : ∀ i, 1376 ≤ i → i < 1392 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1376ok) (singleton row1377ok)) (joinRanges (singleton row1378ok) (singleton row1379ok))) (joinRanges (joinRanges (singleton row1380ok) (singleton row1381ok)) (joinRanges (singleton row1382ok) (singleton row1383ok)))) (joinRanges (joinRanges (joinRanges (singleton row1384ok) (singleton row1385ok)) (joinRanges (singleton row1386ok) (singleton row1387ok))) (joinRanges (joinRanges (singleton row1388ok) (singleton row1389ok)) (joinRanges (singleton row1390ok) (singleton row1391ok)))))
end Folkman.Solution.RoundTwo.Record
