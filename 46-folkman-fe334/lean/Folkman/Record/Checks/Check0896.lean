import Folkman.Record.Checks.Check0800
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row896ok : ∀ s : OrbitMatrix.Shift, Good 896 s := by decide +kernel
private theorem row897ok : ∀ s : OrbitMatrix.Shift, Good 897 s := by decide +kernel
private theorem row898ok : ∀ s : OrbitMatrix.Shift, Good 898 s := by decide +kernel
private theorem row899ok : ∀ s : OrbitMatrix.Shift, Good 899 s := by decide +kernel
private theorem row900ok : ∀ s : OrbitMatrix.Shift, Good 900 s := by decide +kernel
private theorem row901ok : ∀ s : OrbitMatrix.Shift, Good 901 s := by decide +kernel
private theorem row902ok : ∀ s : OrbitMatrix.Shift, Good 902 s := by decide +kernel
private theorem row903ok : ∀ s : OrbitMatrix.Shift, Good 903 s := by decide +kernel
private theorem row904ok : ∀ s : OrbitMatrix.Shift, Good 904 s := by decide +kernel
private theorem row905ok : ∀ s : OrbitMatrix.Shift, Good 905 s := by decide +kernel
private theorem row906ok : ∀ s : OrbitMatrix.Shift, Good 906 s := by decide +kernel
private theorem row907ok : ∀ s : OrbitMatrix.Shift, Good 907 s := by decide +kernel
private theorem row908ok : ∀ s : OrbitMatrix.Shift, Good 908 s := by decide +kernel
private theorem row909ok : ∀ s : OrbitMatrix.Shift, Good 909 s := by decide +kernel
private theorem row910ok : ∀ s : OrbitMatrix.Shift, Good 910 s := by decide +kernel
private theorem row911ok : ∀ s : OrbitMatrix.Shift, Good 911 s := by decide +kernel
theorem check896 : ∀ i, 896 ≤ i → i < 912 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row896ok) (singleton row897ok)) (joinRanges (singleton row898ok) (singleton row899ok))) (joinRanges (joinRanges (singleton row900ok) (singleton row901ok)) (joinRanges (singleton row902ok) (singleton row903ok)))) (joinRanges (joinRanges (joinRanges (singleton row904ok) (singleton row905ok)) (joinRanges (singleton row906ok) (singleton row907ok))) (joinRanges (joinRanges (singleton row908ok) (singleton row909ok)) (joinRanges (singleton row910ok) (singleton row911ok)))))
end Folkman.Solution.RoundTwo.Record
