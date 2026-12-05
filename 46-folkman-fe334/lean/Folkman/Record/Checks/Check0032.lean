import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row32ok : ∀ s : OrbitMatrix.Shift, Good 32 s := by decide +kernel
private theorem row33ok : ∀ s : OrbitMatrix.Shift, Good 33 s := by decide +kernel
private theorem row34ok : ∀ s : OrbitMatrix.Shift, Good 34 s := by decide +kernel
private theorem row35ok : ∀ s : OrbitMatrix.Shift, Good 35 s := by decide +kernel
private theorem row36ok : ∀ s : OrbitMatrix.Shift, Good 36 s := by decide +kernel
private theorem row37ok : ∀ s : OrbitMatrix.Shift, Good 37 s := by decide +kernel
private theorem row38ok : ∀ s : OrbitMatrix.Shift, Good 38 s := by decide +kernel
private theorem row39ok : ∀ s : OrbitMatrix.Shift, Good 39 s := by decide +kernel
private theorem row40ok : ∀ s : OrbitMatrix.Shift, Good 40 s := by decide +kernel
private theorem row41ok : ∀ s : OrbitMatrix.Shift, Good 41 s := by decide +kernel
private theorem row42ok : ∀ s : OrbitMatrix.Shift, Good 42 s := by decide +kernel
private theorem row43ok : ∀ s : OrbitMatrix.Shift, Good 43 s := by decide +kernel
private theorem row44ok : ∀ s : OrbitMatrix.Shift, Good 44 s := by decide +kernel
private theorem row45ok : ∀ s : OrbitMatrix.Shift, Good 45 s := by decide +kernel
private theorem row46ok : ∀ s : OrbitMatrix.Shift, Good 46 s := by decide +kernel
private theorem row47ok : ∀ s : OrbitMatrix.Shift, Good 47 s := by decide +kernel
theorem check32 : ∀ i, 32 ≤ i → i < 48 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row32ok) (singleton row33ok)) (joinRanges (singleton row34ok) (singleton row35ok))) (joinRanges (joinRanges (singleton row36ok) (singleton row37ok)) (joinRanges (singleton row38ok) (singleton row39ok)))) (joinRanges (joinRanges (joinRanges (singleton row40ok) (singleton row41ok)) (joinRanges (singleton row42ok) (singleton row43ok))) (joinRanges (joinRanges (singleton row44ok) (singleton row45ok)) (joinRanges (singleton row46ok) (singleton row47ok)))))
end Folkman.Solution.RoundTwo.Record
