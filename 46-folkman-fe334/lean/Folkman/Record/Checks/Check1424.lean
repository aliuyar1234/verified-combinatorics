import Folkman.Record.Checks.Check1328
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1424ok : ∀ s : OrbitMatrix.Shift, Good 1424 s := by decide +kernel
private theorem row1425ok : ∀ s : OrbitMatrix.Shift, Good 1425 s := by decide +kernel
private theorem row1426ok : ∀ s : OrbitMatrix.Shift, Good 1426 s := by decide +kernel
private theorem row1427ok : ∀ s : OrbitMatrix.Shift, Good 1427 s := by decide +kernel
private theorem row1428ok : ∀ s : OrbitMatrix.Shift, Good 1428 s := by decide +kernel
private theorem row1429ok : ∀ s : OrbitMatrix.Shift, Good 1429 s := by decide +kernel
private theorem row1430ok : ∀ s : OrbitMatrix.Shift, Good 1430 s := by decide +kernel
private theorem row1431ok : ∀ s : OrbitMatrix.Shift, Good 1431 s := by decide +kernel
private theorem row1432ok : ∀ s : OrbitMatrix.Shift, Good 1432 s := by decide +kernel
private theorem row1433ok : ∀ s : OrbitMatrix.Shift, Good 1433 s := by decide +kernel
private theorem row1434ok : ∀ s : OrbitMatrix.Shift, Good 1434 s := by decide +kernel
private theorem row1435ok : ∀ s : OrbitMatrix.Shift, Good 1435 s := by decide +kernel
private theorem row1436ok : ∀ s : OrbitMatrix.Shift, Good 1436 s := by decide +kernel
private theorem row1437ok : ∀ s : OrbitMatrix.Shift, Good 1437 s := by decide +kernel
private theorem row1438ok : ∀ s : OrbitMatrix.Shift, Good 1438 s := by decide +kernel
private theorem row1439ok : ∀ s : OrbitMatrix.Shift, Good 1439 s := by decide +kernel
theorem check1424 : ∀ i, 1424 ≤ i → i < 1440 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1424ok) (singleton row1425ok)) (joinRanges (singleton row1426ok) (singleton row1427ok))) (joinRanges (joinRanges (singleton row1428ok) (singleton row1429ok)) (joinRanges (singleton row1430ok) (singleton row1431ok)))) (joinRanges (joinRanges (joinRanges (singleton row1432ok) (singleton row1433ok)) (joinRanges (singleton row1434ok) (singleton row1435ok))) (joinRanges (joinRanges (singleton row1436ok) (singleton row1437ok)) (joinRanges (singleton row1438ok) (singleton row1439ok)))))
end Folkman.Solution.RoundTwo.Record
