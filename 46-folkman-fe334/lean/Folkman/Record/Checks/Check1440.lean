import Folkman.Record.Checks.Check1344
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1440ok : ∀ s : OrbitMatrix.Shift, Good 1440 s := by decide +kernel
private theorem row1441ok : ∀ s : OrbitMatrix.Shift, Good 1441 s := by decide +kernel
private theorem row1442ok : ∀ s : OrbitMatrix.Shift, Good 1442 s := by decide +kernel
private theorem row1443ok : ∀ s : OrbitMatrix.Shift, Good 1443 s := by decide +kernel
private theorem row1444ok : ∀ s : OrbitMatrix.Shift, Good 1444 s := by decide +kernel
private theorem row1445ok : ∀ s : OrbitMatrix.Shift, Good 1445 s := by decide +kernel
private theorem row1446ok : ∀ s : OrbitMatrix.Shift, Good 1446 s := by decide +kernel
private theorem row1447ok : ∀ s : OrbitMatrix.Shift, Good 1447 s := by decide +kernel
private theorem row1448ok : ∀ s : OrbitMatrix.Shift, Good 1448 s := by decide +kernel
private theorem row1449ok : ∀ s : OrbitMatrix.Shift, Good 1449 s := by decide +kernel
private theorem row1450ok : ∀ s : OrbitMatrix.Shift, Good 1450 s := by decide +kernel
private theorem row1451ok : ∀ s : OrbitMatrix.Shift, Good 1451 s := by decide +kernel
private theorem row1452ok : ∀ s : OrbitMatrix.Shift, Good 1452 s := by decide +kernel
private theorem row1453ok : ∀ s : OrbitMatrix.Shift, Good 1453 s := by decide +kernel
private theorem row1454ok : ∀ s : OrbitMatrix.Shift, Good 1454 s := by decide +kernel
private theorem row1455ok : ∀ s : OrbitMatrix.Shift, Good 1455 s := by decide +kernel
theorem check1440 : ∀ i, 1440 ≤ i → i < 1456 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1440ok) (singleton row1441ok)) (joinRanges (singleton row1442ok) (singleton row1443ok))) (joinRanges (joinRanges (singleton row1444ok) (singleton row1445ok)) (joinRanges (singleton row1446ok) (singleton row1447ok)))) (joinRanges (joinRanges (joinRanges (singleton row1448ok) (singleton row1449ok)) (joinRanges (singleton row1450ok) (singleton row1451ok))) (joinRanges (joinRanges (singleton row1452ok) (singleton row1453ok)) (joinRanges (singleton row1454ok) (singleton row1455ok)))))
end Folkman.Solution.RoundTwo.Record
