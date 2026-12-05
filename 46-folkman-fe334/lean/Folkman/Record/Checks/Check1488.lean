import Folkman.Record.Checks.Check1392
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1488ok : ∀ s : OrbitMatrix.Shift, Good 1488 s := by decide +kernel
private theorem row1489ok : ∀ s : OrbitMatrix.Shift, Good 1489 s := by decide +kernel
private theorem row1490ok : ∀ s : OrbitMatrix.Shift, Good 1490 s := by decide +kernel
private theorem row1491ok : ∀ s : OrbitMatrix.Shift, Good 1491 s := by decide +kernel
private theorem row1492ok : ∀ s : OrbitMatrix.Shift, Good 1492 s := by decide +kernel
private theorem row1493ok : ∀ s : OrbitMatrix.Shift, Good 1493 s := by decide +kernel
private theorem row1494ok : ∀ s : OrbitMatrix.Shift, Good 1494 s := by decide +kernel
private theorem row1495ok : ∀ s : OrbitMatrix.Shift, Good 1495 s := by decide +kernel
private theorem row1496ok : ∀ s : OrbitMatrix.Shift, Good 1496 s := by decide +kernel
private theorem row1497ok : ∀ s : OrbitMatrix.Shift, Good 1497 s := by decide +kernel
private theorem row1498ok : ∀ s : OrbitMatrix.Shift, Good 1498 s := by decide +kernel
private theorem row1499ok : ∀ s : OrbitMatrix.Shift, Good 1499 s := by decide +kernel
private theorem row1500ok : ∀ s : OrbitMatrix.Shift, Good 1500 s := by decide +kernel
private theorem row1501ok : ∀ s : OrbitMatrix.Shift, Good 1501 s := by decide +kernel
private theorem row1502ok : ∀ s : OrbitMatrix.Shift, Good 1502 s := by decide +kernel
private theorem row1503ok : ∀ s : OrbitMatrix.Shift, Good 1503 s := by decide +kernel
theorem check1488 : ∀ i, 1488 ≤ i → i < 1504 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1488ok) (singleton row1489ok)) (joinRanges (singleton row1490ok) (singleton row1491ok))) (joinRanges (joinRanges (singleton row1492ok) (singleton row1493ok)) (joinRanges (singleton row1494ok) (singleton row1495ok)))) (joinRanges (joinRanges (joinRanges (singleton row1496ok) (singleton row1497ok)) (joinRanges (singleton row1498ok) (singleton row1499ok))) (joinRanges (joinRanges (singleton row1500ok) (singleton row1501ok)) (joinRanges (singleton row1502ok) (singleton row1503ok)))))
end Folkman.Solution.RoundTwo.Record
