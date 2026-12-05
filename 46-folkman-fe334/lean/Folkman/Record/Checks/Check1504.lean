import Folkman.Record.Checks.Check1408
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1504ok : ∀ s : OrbitMatrix.Shift, Good 1504 s := by decide +kernel
private theorem row1505ok : ∀ s : OrbitMatrix.Shift, Good 1505 s := by decide +kernel
private theorem row1506ok : ∀ s : OrbitMatrix.Shift, Good 1506 s := by decide +kernel
private theorem row1507ok : ∀ s : OrbitMatrix.Shift, Good 1507 s := by decide +kernel
private theorem row1508ok : ∀ s : OrbitMatrix.Shift, Good 1508 s := by decide +kernel
private theorem row1509ok : ∀ s : OrbitMatrix.Shift, Good 1509 s := by decide +kernel
private theorem row1510ok : ∀ s : OrbitMatrix.Shift, Good 1510 s := by decide +kernel
private theorem row1511ok : ∀ s : OrbitMatrix.Shift, Good 1511 s := by decide +kernel
private theorem row1512ok : ∀ s : OrbitMatrix.Shift, Good 1512 s := by decide +kernel
private theorem row1513ok : ∀ s : OrbitMatrix.Shift, Good 1513 s := by decide +kernel
private theorem row1514ok : ∀ s : OrbitMatrix.Shift, Good 1514 s := by decide +kernel
private theorem row1515ok : ∀ s : OrbitMatrix.Shift, Good 1515 s := by decide +kernel
private theorem row1516ok : ∀ s : OrbitMatrix.Shift, Good 1516 s := by decide +kernel
private theorem row1517ok : ∀ s : OrbitMatrix.Shift, Good 1517 s := by decide +kernel
private theorem row1518ok : ∀ s : OrbitMatrix.Shift, Good 1518 s := by decide +kernel
private theorem row1519ok : ∀ s : OrbitMatrix.Shift, Good 1519 s := by decide +kernel
theorem check1504 : ∀ i, 1504 ≤ i → i < 1520 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1504ok) (singleton row1505ok)) (joinRanges (singleton row1506ok) (singleton row1507ok))) (joinRanges (joinRanges (singleton row1508ok) (singleton row1509ok)) (joinRanges (singleton row1510ok) (singleton row1511ok)))) (joinRanges (joinRanges (joinRanges (singleton row1512ok) (singleton row1513ok)) (joinRanges (singleton row1514ok) (singleton row1515ok))) (joinRanges (joinRanges (singleton row1516ok) (singleton row1517ok)) (joinRanges (singleton row1518ok) (singleton row1519ok)))))
end Folkman.Solution.RoundTwo.Record
