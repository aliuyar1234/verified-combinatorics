import Folkman.Record.Checks.Check1440
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1536ok : ∀ s : OrbitMatrix.Shift, Good 1536 s := by decide +kernel
private theorem row1537ok : ∀ s : OrbitMatrix.Shift, Good 1537 s := by decide +kernel
private theorem row1538ok : ∀ s : OrbitMatrix.Shift, Good 1538 s := by decide +kernel
private theorem row1539ok : ∀ s : OrbitMatrix.Shift, Good 1539 s := by decide +kernel
private theorem row1540ok : ∀ s : OrbitMatrix.Shift, Good 1540 s := by decide +kernel
private theorem row1541ok : ∀ s : OrbitMatrix.Shift, Good 1541 s := by decide +kernel
private theorem row1542ok : ∀ s : OrbitMatrix.Shift, Good 1542 s := by decide +kernel
private theorem row1543ok : ∀ s : OrbitMatrix.Shift, Good 1543 s := by decide +kernel
private theorem row1544ok : ∀ s : OrbitMatrix.Shift, Good 1544 s := by decide +kernel
private theorem row1545ok : ∀ s : OrbitMatrix.Shift, Good 1545 s := by decide +kernel
private theorem row1546ok : ∀ s : OrbitMatrix.Shift, Good 1546 s := by decide +kernel
private theorem row1547ok : ∀ s : OrbitMatrix.Shift, Good 1547 s := by decide +kernel
private theorem row1548ok : ∀ s : OrbitMatrix.Shift, Good 1548 s := by decide +kernel
private theorem row1549ok : ∀ s : OrbitMatrix.Shift, Good 1549 s := by decide +kernel
private theorem row1550ok : ∀ s : OrbitMatrix.Shift, Good 1550 s := by decide +kernel
private theorem row1551ok : ∀ s : OrbitMatrix.Shift, Good 1551 s := by decide +kernel
theorem check1536 : ∀ i, 1536 ≤ i → i < 1552 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1536ok) (singleton row1537ok)) (joinRanges (singleton row1538ok) (singleton row1539ok))) (joinRanges (joinRanges (singleton row1540ok) (singleton row1541ok)) (joinRanges (singleton row1542ok) (singleton row1543ok)))) (joinRanges (joinRanges (joinRanges (singleton row1544ok) (singleton row1545ok)) (joinRanges (singleton row1546ok) (singleton row1547ok))) (joinRanges (joinRanges (singleton row1548ok) (singleton row1549ok)) (joinRanges (singleton row1550ok) (singleton row1551ok)))))
end Folkman.Solution.RoundTwo.Record
