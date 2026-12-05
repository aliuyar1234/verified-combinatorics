import Folkman.Record.Checks.Check1248
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1344ok : ∀ s : OrbitMatrix.Shift, Good 1344 s := by decide +kernel
private theorem row1345ok : ∀ s : OrbitMatrix.Shift, Good 1345 s := by decide +kernel
private theorem row1346ok : ∀ s : OrbitMatrix.Shift, Good 1346 s := by decide +kernel
private theorem row1347ok : ∀ s : OrbitMatrix.Shift, Good 1347 s := by decide +kernel
private theorem row1348ok : ∀ s : OrbitMatrix.Shift, Good 1348 s := by decide +kernel
private theorem row1349ok : ∀ s : OrbitMatrix.Shift, Good 1349 s := by decide +kernel
private theorem row1350ok : ∀ s : OrbitMatrix.Shift, Good 1350 s := by decide +kernel
private theorem row1351ok : ∀ s : OrbitMatrix.Shift, Good 1351 s := by decide +kernel
private theorem row1352ok : ∀ s : OrbitMatrix.Shift, Good 1352 s := by decide +kernel
private theorem row1353ok : ∀ s : OrbitMatrix.Shift, Good 1353 s := by decide +kernel
private theorem row1354ok : ∀ s : OrbitMatrix.Shift, Good 1354 s := by decide +kernel
private theorem row1355ok : ∀ s : OrbitMatrix.Shift, Good 1355 s := by decide +kernel
private theorem row1356ok : ∀ s : OrbitMatrix.Shift, Good 1356 s := by decide +kernel
private theorem row1357ok : ∀ s : OrbitMatrix.Shift, Good 1357 s := by decide +kernel
private theorem row1358ok : ∀ s : OrbitMatrix.Shift, Good 1358 s := by decide +kernel
private theorem row1359ok : ∀ s : OrbitMatrix.Shift, Good 1359 s := by decide +kernel
theorem check1344 : ∀ i, 1344 ≤ i → i < 1360 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1344ok) (singleton row1345ok)) (joinRanges (singleton row1346ok) (singleton row1347ok))) (joinRanges (joinRanges (singleton row1348ok) (singleton row1349ok)) (joinRanges (singleton row1350ok) (singleton row1351ok)))) (joinRanges (joinRanges (joinRanges (singleton row1352ok) (singleton row1353ok)) (joinRanges (singleton row1354ok) (singleton row1355ok))) (joinRanges (joinRanges (singleton row1356ok) (singleton row1357ok)) (joinRanges (singleton row1358ok) (singleton row1359ok)))))
end Folkman.Solution.RoundTwo.Record
