import Folkman.Record.Checks.Check1296
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1392ok : ∀ s : OrbitMatrix.Shift, Good 1392 s := by decide +kernel
private theorem row1393ok : ∀ s : OrbitMatrix.Shift, Good 1393 s := by decide +kernel
private theorem row1394ok : ∀ s : OrbitMatrix.Shift, Good 1394 s := by decide +kernel
private theorem row1395ok : ∀ s : OrbitMatrix.Shift, Good 1395 s := by decide +kernel
private theorem row1396ok : ∀ s : OrbitMatrix.Shift, Good 1396 s := by decide +kernel
private theorem row1397ok : ∀ s : OrbitMatrix.Shift, Good 1397 s := by decide +kernel
private theorem row1398ok : ∀ s : OrbitMatrix.Shift, Good 1398 s := by decide +kernel
private theorem row1399ok : ∀ s : OrbitMatrix.Shift, Good 1399 s := by decide +kernel
private theorem row1400ok : ∀ s : OrbitMatrix.Shift, Good 1400 s := by decide +kernel
private theorem row1401ok : ∀ s : OrbitMatrix.Shift, Good 1401 s := by decide +kernel
private theorem row1402ok : ∀ s : OrbitMatrix.Shift, Good 1402 s := by decide +kernel
private theorem row1403ok : ∀ s : OrbitMatrix.Shift, Good 1403 s := by decide +kernel
private theorem row1404ok : ∀ s : OrbitMatrix.Shift, Good 1404 s := by decide +kernel
private theorem row1405ok : ∀ s : OrbitMatrix.Shift, Good 1405 s := by decide +kernel
private theorem row1406ok : ∀ s : OrbitMatrix.Shift, Good 1406 s := by decide +kernel
private theorem row1407ok : ∀ s : OrbitMatrix.Shift, Good 1407 s := by decide +kernel
theorem check1392 : ∀ i, 1392 ≤ i → i < 1408 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1392ok) (singleton row1393ok)) (joinRanges (singleton row1394ok) (singleton row1395ok))) (joinRanges (joinRanges (singleton row1396ok) (singleton row1397ok)) (joinRanges (singleton row1398ok) (singleton row1399ok)))) (joinRanges (joinRanges (joinRanges (singleton row1400ok) (singleton row1401ok)) (joinRanges (singleton row1402ok) (singleton row1403ok))) (joinRanges (joinRanges (singleton row1404ok) (singleton row1405ok)) (joinRanges (singleton row1406ok) (singleton row1407ok)))))
end Folkman.Solution.RoundTwo.Record
