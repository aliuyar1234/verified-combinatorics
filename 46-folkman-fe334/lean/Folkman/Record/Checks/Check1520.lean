import Folkman.Record.Checks.Check1424
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1520ok : ∀ s : OrbitMatrix.Shift, Good 1520 s := by decide +kernel
private theorem row1521ok : ∀ s : OrbitMatrix.Shift, Good 1521 s := by decide +kernel
private theorem row1522ok : ∀ s : OrbitMatrix.Shift, Good 1522 s := by decide +kernel
private theorem row1523ok : ∀ s : OrbitMatrix.Shift, Good 1523 s := by decide +kernel
private theorem row1524ok : ∀ s : OrbitMatrix.Shift, Good 1524 s := by decide +kernel
private theorem row1525ok : ∀ s : OrbitMatrix.Shift, Good 1525 s := by decide +kernel
private theorem row1526ok : ∀ s : OrbitMatrix.Shift, Good 1526 s := by decide +kernel
private theorem row1527ok : ∀ s : OrbitMatrix.Shift, Good 1527 s := by decide +kernel
private theorem row1528ok : ∀ s : OrbitMatrix.Shift, Good 1528 s := by decide +kernel
private theorem row1529ok : ∀ s : OrbitMatrix.Shift, Good 1529 s := by decide +kernel
private theorem row1530ok : ∀ s : OrbitMatrix.Shift, Good 1530 s := by decide +kernel
private theorem row1531ok : ∀ s : OrbitMatrix.Shift, Good 1531 s := by decide +kernel
private theorem row1532ok : ∀ s : OrbitMatrix.Shift, Good 1532 s := by decide +kernel
private theorem row1533ok : ∀ s : OrbitMatrix.Shift, Good 1533 s := by decide +kernel
private theorem row1534ok : ∀ s : OrbitMatrix.Shift, Good 1534 s := by decide +kernel
private theorem row1535ok : ∀ s : OrbitMatrix.Shift, Good 1535 s := by decide +kernel
theorem check1520 : ∀ i, 1520 ≤ i → i < 1536 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1520ok) (singleton row1521ok)) (joinRanges (singleton row1522ok) (singleton row1523ok))) (joinRanges (joinRanges (singleton row1524ok) (singleton row1525ok)) (joinRanges (singleton row1526ok) (singleton row1527ok)))) (joinRanges (joinRanges (joinRanges (singleton row1528ok) (singleton row1529ok)) (joinRanges (singleton row1530ok) (singleton row1531ok))) (joinRanges (joinRanges (singleton row1532ok) (singleton row1533ok)) (joinRanges (singleton row1534ok) (singleton row1535ok)))))
end Folkman.Solution.RoundTwo.Record
