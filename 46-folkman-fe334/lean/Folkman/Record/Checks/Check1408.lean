import Folkman.Record.Checks.Check1312
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1408ok : ∀ s : OrbitMatrix.Shift, Good 1408 s := by decide +kernel
private theorem row1409ok : ∀ s : OrbitMatrix.Shift, Good 1409 s := by decide +kernel
private theorem row1410ok : ∀ s : OrbitMatrix.Shift, Good 1410 s := by decide +kernel
private theorem row1411ok : ∀ s : OrbitMatrix.Shift, Good 1411 s := by decide +kernel
private theorem row1412ok : ∀ s : OrbitMatrix.Shift, Good 1412 s := by decide +kernel
private theorem row1413ok : ∀ s : OrbitMatrix.Shift, Good 1413 s := by decide +kernel
private theorem row1414ok : ∀ s : OrbitMatrix.Shift, Good 1414 s := by decide +kernel
private theorem row1415ok : ∀ s : OrbitMatrix.Shift, Good 1415 s := by decide +kernel
private theorem row1416ok : ∀ s : OrbitMatrix.Shift, Good 1416 s := by decide +kernel
private theorem row1417ok : ∀ s : OrbitMatrix.Shift, Good 1417 s := by decide +kernel
private theorem row1418ok : ∀ s : OrbitMatrix.Shift, Good 1418 s := by decide +kernel
private theorem row1419ok : ∀ s : OrbitMatrix.Shift, Good 1419 s := by decide +kernel
private theorem row1420ok : ∀ s : OrbitMatrix.Shift, Good 1420 s := by decide +kernel
private theorem row1421ok : ∀ s : OrbitMatrix.Shift, Good 1421 s := by decide +kernel
private theorem row1422ok : ∀ s : OrbitMatrix.Shift, Good 1422 s := by decide +kernel
private theorem row1423ok : ∀ s : OrbitMatrix.Shift, Good 1423 s := by decide +kernel
theorem check1408 : ∀ i, 1408 ≤ i → i < 1424 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1408ok) (singleton row1409ok)) (joinRanges (singleton row1410ok) (singleton row1411ok))) (joinRanges (joinRanges (singleton row1412ok) (singleton row1413ok)) (joinRanges (singleton row1414ok) (singleton row1415ok)))) (joinRanges (joinRanges (joinRanges (singleton row1416ok) (singleton row1417ok)) (joinRanges (singleton row1418ok) (singleton row1419ok))) (joinRanges (joinRanges (singleton row1420ok) (singleton row1421ok)) (joinRanges (singleton row1422ok) (singleton row1423ok)))))
end Folkman.Solution.RoundTwo.Record
