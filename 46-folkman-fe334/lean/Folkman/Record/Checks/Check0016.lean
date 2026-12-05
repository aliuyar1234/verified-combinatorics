import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row16ok : ∀ s : OrbitMatrix.Shift, Good 16 s := by decide +kernel
private theorem row17ok : ∀ s : OrbitMatrix.Shift, Good 17 s := by decide +kernel
private theorem row18ok : ∀ s : OrbitMatrix.Shift, Good 18 s := by decide +kernel
private theorem row19ok : ∀ s : OrbitMatrix.Shift, Good 19 s := by decide +kernel
private theorem row20ok : ∀ s : OrbitMatrix.Shift, Good 20 s := by decide +kernel
private theorem row21ok : ∀ s : OrbitMatrix.Shift, Good 21 s := by decide +kernel
private theorem row22ok : ∀ s : OrbitMatrix.Shift, Good 22 s := by decide +kernel
private theorem row23ok : ∀ s : OrbitMatrix.Shift, Good 23 s := by decide +kernel
private theorem row24ok : ∀ s : OrbitMatrix.Shift, Good 24 s := by decide +kernel
private theorem row25ok : ∀ s : OrbitMatrix.Shift, Good 25 s := by decide +kernel
private theorem row26ok : ∀ s : OrbitMatrix.Shift, Good 26 s := by decide +kernel
private theorem row27ok : ∀ s : OrbitMatrix.Shift, Good 27 s := by decide +kernel
private theorem row28ok : ∀ s : OrbitMatrix.Shift, Good 28 s := by decide +kernel
private theorem row29ok : ∀ s : OrbitMatrix.Shift, Good 29 s := by decide +kernel
private theorem row30ok : ∀ s : OrbitMatrix.Shift, Good 30 s := by decide +kernel
private theorem row31ok : ∀ s : OrbitMatrix.Shift, Good 31 s := by decide +kernel
theorem check16 : ∀ i, 16 ≤ i → i < 32 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row16ok) (singleton row17ok)) (joinRanges (singleton row18ok) (singleton row19ok))) (joinRanges (joinRanges (singleton row20ok) (singleton row21ok)) (joinRanges (singleton row22ok) (singleton row23ok)))) (joinRanges (joinRanges (joinRanges (singleton row24ok) (singleton row25ok)) (joinRanges (singleton row26ok) (singleton row27ok))) (joinRanges (joinRanges (singleton row28ok) (singleton row29ok)) (joinRanges (singleton row30ok) (singleton row31ok)))))
end Folkman.Solution.RoundTwo.Record
