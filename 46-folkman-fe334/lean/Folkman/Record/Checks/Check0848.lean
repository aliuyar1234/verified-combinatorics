import Folkman.Record.Checks.Check0752
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row848ok : ∀ s : OrbitMatrix.Shift, Good 848 s := by decide +kernel
private theorem row849ok : ∀ s : OrbitMatrix.Shift, Good 849 s := by decide +kernel
private theorem row850ok : ∀ s : OrbitMatrix.Shift, Good 850 s := by decide +kernel
private theorem row851ok : ∀ s : OrbitMatrix.Shift, Good 851 s := by decide +kernel
private theorem row852ok : ∀ s : OrbitMatrix.Shift, Good 852 s := by decide +kernel
private theorem row853ok : ∀ s : OrbitMatrix.Shift, Good 853 s := by decide +kernel
private theorem row854ok : ∀ s : OrbitMatrix.Shift, Good 854 s := by decide +kernel
private theorem row855ok : ∀ s : OrbitMatrix.Shift, Good 855 s := by decide +kernel
private theorem row856ok : ∀ s : OrbitMatrix.Shift, Good 856 s := by decide +kernel
private theorem row857ok : ∀ s : OrbitMatrix.Shift, Good 857 s := by decide +kernel
private theorem row858ok : ∀ s : OrbitMatrix.Shift, Good 858 s := by decide +kernel
private theorem row859ok : ∀ s : OrbitMatrix.Shift, Good 859 s := by decide +kernel
private theorem row860ok : ∀ s : OrbitMatrix.Shift, Good 860 s := by decide +kernel
private theorem row861ok : ∀ s : OrbitMatrix.Shift, Good 861 s := by decide +kernel
private theorem row862ok : ∀ s : OrbitMatrix.Shift, Good 862 s := by decide +kernel
private theorem row863ok : ∀ s : OrbitMatrix.Shift, Good 863 s := by decide +kernel
theorem check848 : ∀ i, 848 ≤ i → i < 864 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row848ok) (singleton row849ok)) (joinRanges (singleton row850ok) (singleton row851ok))) (joinRanges (joinRanges (singleton row852ok) (singleton row853ok)) (joinRanges (singleton row854ok) (singleton row855ok)))) (joinRanges (joinRanges (joinRanges (singleton row856ok) (singleton row857ok)) (joinRanges (singleton row858ok) (singleton row859ok))) (joinRanges (joinRanges (singleton row860ok) (singleton row861ok)) (joinRanges (singleton row862ok) (singleton row863ok)))))
end Folkman.Solution.RoundTwo.Record
