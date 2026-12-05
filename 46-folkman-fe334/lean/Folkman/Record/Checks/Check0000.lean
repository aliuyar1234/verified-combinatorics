import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row0ok : ∀ s : OrbitMatrix.Shift, Good 0 s := by decide +kernel
private theorem row1ok : ∀ s : OrbitMatrix.Shift, Good 1 s := by decide +kernel
private theorem row2ok : ∀ s : OrbitMatrix.Shift, Good 2 s := by decide +kernel
private theorem row3ok : ∀ s : OrbitMatrix.Shift, Good 3 s := by decide +kernel
private theorem row4ok : ∀ s : OrbitMatrix.Shift, Good 4 s := by decide +kernel
private theorem row5ok : ∀ s : OrbitMatrix.Shift, Good 5 s := by decide +kernel
private theorem row6ok : ∀ s : OrbitMatrix.Shift, Good 6 s := by decide +kernel
private theorem row7ok : ∀ s : OrbitMatrix.Shift, Good 7 s := by decide +kernel
private theorem row8ok : ∀ s : OrbitMatrix.Shift, Good 8 s := by decide +kernel
private theorem row9ok : ∀ s : OrbitMatrix.Shift, Good 9 s := by decide +kernel
private theorem row10ok : ∀ s : OrbitMatrix.Shift, Good 10 s := by decide +kernel
private theorem row11ok : ∀ s : OrbitMatrix.Shift, Good 11 s := by decide +kernel
private theorem row12ok : ∀ s : OrbitMatrix.Shift, Good 12 s := by decide +kernel
private theorem row13ok : ∀ s : OrbitMatrix.Shift, Good 13 s := by decide +kernel
private theorem row14ok : ∀ s : OrbitMatrix.Shift, Good 14 s := by decide +kernel
private theorem row15ok : ∀ s : OrbitMatrix.Shift, Good 15 s := by decide +kernel
theorem check0 : ∀ i, 0 ≤ i → i < 16 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row0ok) (singleton row1ok)) (joinRanges (singleton row2ok) (singleton row3ok))) (joinRanges (joinRanges (singleton row4ok) (singleton row5ok)) (joinRanges (singleton row6ok) (singleton row7ok)))) (joinRanges (joinRanges (joinRanges (singleton row8ok) (singleton row9ok)) (joinRanges (singleton row10ok) (singleton row11ok))) (joinRanges (joinRanges (singleton row12ok) (singleton row13ok)) (joinRanges (singleton row14ok) (singleton row15ok)))))
end Folkman.Solution.RoundTwo.Record
