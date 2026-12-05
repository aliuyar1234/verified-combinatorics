import Folkman.Record.Checks.Check2960
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3056ok : ∀ s : OrbitMatrix.Shift, Good 3056 s := by decide +kernel
private theorem row3057ok : ∀ s : OrbitMatrix.Shift, Good 3057 s := by decide +kernel
private theorem row3058ok : ∀ s : OrbitMatrix.Shift, Good 3058 s := by decide +kernel
private theorem row3059ok : ∀ s : OrbitMatrix.Shift, Good 3059 s := by decide +kernel
private theorem row3060ok : ∀ s : OrbitMatrix.Shift, Good 3060 s := by decide +kernel
private theorem row3061ok : ∀ s : OrbitMatrix.Shift, Good 3061 s := by decide +kernel
private theorem row3062ok : ∀ s : OrbitMatrix.Shift, Good 3062 s := by decide +kernel
private theorem row3063ok : ∀ s : OrbitMatrix.Shift, Good 3063 s := by decide +kernel
private theorem row3064ok : ∀ s : OrbitMatrix.Shift, Good 3064 s := by decide +kernel
private theorem row3065ok : ∀ s : OrbitMatrix.Shift, Good 3065 s := by decide +kernel
private theorem row3066ok : ∀ s : OrbitMatrix.Shift, Good 3066 s := by decide +kernel
private theorem row3067ok : ∀ s : OrbitMatrix.Shift, Good 3067 s := by decide +kernel
private theorem row3068ok : ∀ s : OrbitMatrix.Shift, Good 3068 s := by decide +kernel
private theorem row3069ok : ∀ s : OrbitMatrix.Shift, Good 3069 s := by decide +kernel
private theorem row3070ok : ∀ s : OrbitMatrix.Shift, Good 3070 s := by decide +kernel
private theorem row3071ok : ∀ s : OrbitMatrix.Shift, Good 3071 s := by decide +kernel
theorem check3056 : ∀ i, 3056 ≤ i → i < 3072 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3056ok) (singleton row3057ok)) (joinRanges (singleton row3058ok) (singleton row3059ok))) (joinRanges (joinRanges (singleton row3060ok) (singleton row3061ok)) (joinRanges (singleton row3062ok) (singleton row3063ok)))) (joinRanges (joinRanges (joinRanges (singleton row3064ok) (singleton row3065ok)) (joinRanges (singleton row3066ok) (singleton row3067ok))) (joinRanges (joinRanges (singleton row3068ok) (singleton row3069ok)) (joinRanges (singleton row3070ok) (singleton row3071ok)))))
end Folkman.Solution.RoundTwo.Record
