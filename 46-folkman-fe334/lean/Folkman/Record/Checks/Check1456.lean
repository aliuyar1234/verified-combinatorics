import Folkman.Record.Checks.Check1360
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1456ok : ∀ s : OrbitMatrix.Shift, Good 1456 s := by decide +kernel
private theorem row1457ok : ∀ s : OrbitMatrix.Shift, Good 1457 s := by decide +kernel
private theorem row1458ok : ∀ s : OrbitMatrix.Shift, Good 1458 s := by decide +kernel
private theorem row1459ok : ∀ s : OrbitMatrix.Shift, Good 1459 s := by decide +kernel
private theorem row1460ok : ∀ s : OrbitMatrix.Shift, Good 1460 s := by decide +kernel
private theorem row1461ok : ∀ s : OrbitMatrix.Shift, Good 1461 s := by decide +kernel
private theorem row1462ok : ∀ s : OrbitMatrix.Shift, Good 1462 s := by decide +kernel
private theorem row1463ok : ∀ s : OrbitMatrix.Shift, Good 1463 s := by decide +kernel
private theorem row1464ok : ∀ s : OrbitMatrix.Shift, Good 1464 s := by decide +kernel
private theorem row1465ok : ∀ s : OrbitMatrix.Shift, Good 1465 s := by decide +kernel
private theorem row1466ok : ∀ s : OrbitMatrix.Shift, Good 1466 s := by decide +kernel
private theorem row1467ok : ∀ s : OrbitMatrix.Shift, Good 1467 s := by decide +kernel
private theorem row1468ok : ∀ s : OrbitMatrix.Shift, Good 1468 s := by decide +kernel
private theorem row1469ok : ∀ s : OrbitMatrix.Shift, Good 1469 s := by decide +kernel
private theorem row1470ok : ∀ s : OrbitMatrix.Shift, Good 1470 s := by decide +kernel
private theorem row1471ok : ∀ s : OrbitMatrix.Shift, Good 1471 s := by decide +kernel
theorem check1456 : ∀ i, 1456 ≤ i → i < 1472 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1456ok) (singleton row1457ok)) (joinRanges (singleton row1458ok) (singleton row1459ok))) (joinRanges (joinRanges (singleton row1460ok) (singleton row1461ok)) (joinRanges (singleton row1462ok) (singleton row1463ok)))) (joinRanges (joinRanges (joinRanges (singleton row1464ok) (singleton row1465ok)) (joinRanges (singleton row1466ok) (singleton row1467ok))) (joinRanges (joinRanges (singleton row1468ok) (singleton row1469ok)) (joinRanges (singleton row1470ok) (singleton row1471ok)))))
end Folkman.Solution.RoundTwo.Record
