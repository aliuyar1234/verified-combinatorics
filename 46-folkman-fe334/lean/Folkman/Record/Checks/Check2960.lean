import Folkman.Record.Checks.Check2864
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2960ok : ∀ s : OrbitMatrix.Shift, Good 2960 s := by decide +kernel
private theorem row2961ok : ∀ s : OrbitMatrix.Shift, Good 2961 s := by decide +kernel
private theorem row2962ok : ∀ s : OrbitMatrix.Shift, Good 2962 s := by decide +kernel
private theorem row2963ok : ∀ s : OrbitMatrix.Shift, Good 2963 s := by decide +kernel
private theorem row2964ok : ∀ s : OrbitMatrix.Shift, Good 2964 s := by decide +kernel
private theorem row2965ok : ∀ s : OrbitMatrix.Shift, Good 2965 s := by decide +kernel
private theorem row2966ok : ∀ s : OrbitMatrix.Shift, Good 2966 s := by decide +kernel
private theorem row2967ok : ∀ s : OrbitMatrix.Shift, Good 2967 s := by decide +kernel
private theorem row2968ok : ∀ s : OrbitMatrix.Shift, Good 2968 s := by decide +kernel
private theorem row2969ok : ∀ s : OrbitMatrix.Shift, Good 2969 s := by decide +kernel
private theorem row2970ok : ∀ s : OrbitMatrix.Shift, Good 2970 s := by decide +kernel
private theorem row2971ok : ∀ s : OrbitMatrix.Shift, Good 2971 s := by decide +kernel
private theorem row2972ok : ∀ s : OrbitMatrix.Shift, Good 2972 s := by decide +kernel
private theorem row2973ok : ∀ s : OrbitMatrix.Shift, Good 2973 s := by decide +kernel
private theorem row2974ok : ∀ s : OrbitMatrix.Shift, Good 2974 s := by decide +kernel
private theorem row2975ok : ∀ s : OrbitMatrix.Shift, Good 2975 s := by decide +kernel
theorem check2960 : ∀ i, 2960 ≤ i → i < 2976 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2960ok) (singleton row2961ok)) (joinRanges (singleton row2962ok) (singleton row2963ok))) (joinRanges (joinRanges (singleton row2964ok) (singleton row2965ok)) (joinRanges (singleton row2966ok) (singleton row2967ok)))) (joinRanges (joinRanges (joinRanges (singleton row2968ok) (singleton row2969ok)) (joinRanges (singleton row2970ok) (singleton row2971ok))) (joinRanges (joinRanges (singleton row2972ok) (singleton row2973ok)) (joinRanges (singleton row2974ok) (singleton row2975ok)))))
end Folkman.Solution.RoundTwo.Record
