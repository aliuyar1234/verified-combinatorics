import Folkman.Record.Checks.Check2800
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2896ok : ∀ s : OrbitMatrix.Shift, Good 2896 s := by decide +kernel
private theorem row2897ok : ∀ s : OrbitMatrix.Shift, Good 2897 s := by decide +kernel
private theorem row2898ok : ∀ s : OrbitMatrix.Shift, Good 2898 s := by decide +kernel
private theorem row2899ok : ∀ s : OrbitMatrix.Shift, Good 2899 s := by decide +kernel
private theorem row2900ok : ∀ s : OrbitMatrix.Shift, Good 2900 s := by decide +kernel
private theorem row2901ok : ∀ s : OrbitMatrix.Shift, Good 2901 s := by decide +kernel
private theorem row2902ok : ∀ s : OrbitMatrix.Shift, Good 2902 s := by decide +kernel
private theorem row2903ok : ∀ s : OrbitMatrix.Shift, Good 2903 s := by decide +kernel
private theorem row2904ok : ∀ s : OrbitMatrix.Shift, Good 2904 s := by decide +kernel
private theorem row2905ok : ∀ s : OrbitMatrix.Shift, Good 2905 s := by decide +kernel
private theorem row2906ok : ∀ s : OrbitMatrix.Shift, Good 2906 s := by decide +kernel
private theorem row2907ok : ∀ s : OrbitMatrix.Shift, Good 2907 s := by decide +kernel
private theorem row2908ok : ∀ s : OrbitMatrix.Shift, Good 2908 s := by decide +kernel
private theorem row2909ok : ∀ s : OrbitMatrix.Shift, Good 2909 s := by decide +kernel
private theorem row2910ok : ∀ s : OrbitMatrix.Shift, Good 2910 s := by decide +kernel
private theorem row2911ok : ∀ s : OrbitMatrix.Shift, Good 2911 s := by decide +kernel
theorem check2896 : ∀ i, 2896 ≤ i → i < 2912 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2896ok) (singleton row2897ok)) (joinRanges (singleton row2898ok) (singleton row2899ok))) (joinRanges (joinRanges (singleton row2900ok) (singleton row2901ok)) (joinRanges (singleton row2902ok) (singleton row2903ok)))) (joinRanges (joinRanges (joinRanges (singleton row2904ok) (singleton row2905ok)) (joinRanges (singleton row2906ok) (singleton row2907ok))) (joinRanges (joinRanges (singleton row2908ok) (singleton row2909ok)) (joinRanges (singleton row2910ok) (singleton row2911ok)))))
end Folkman.Solution.RoundTwo.Record
