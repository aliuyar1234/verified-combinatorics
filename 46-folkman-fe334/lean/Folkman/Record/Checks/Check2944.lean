import Folkman.Record.Checks.Check2848
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2944ok : ∀ s : OrbitMatrix.Shift, Good 2944 s := by decide +kernel
private theorem row2945ok : ∀ s : OrbitMatrix.Shift, Good 2945 s := by decide +kernel
private theorem row2946ok : ∀ s : OrbitMatrix.Shift, Good 2946 s := by decide +kernel
private theorem row2947ok : ∀ s : OrbitMatrix.Shift, Good 2947 s := by decide +kernel
private theorem row2948ok : ∀ s : OrbitMatrix.Shift, Good 2948 s := by decide +kernel
private theorem row2949ok : ∀ s : OrbitMatrix.Shift, Good 2949 s := by decide +kernel
private theorem row2950ok : ∀ s : OrbitMatrix.Shift, Good 2950 s := by decide +kernel
private theorem row2951ok : ∀ s : OrbitMatrix.Shift, Good 2951 s := by decide +kernel
private theorem row2952ok : ∀ s : OrbitMatrix.Shift, Good 2952 s := by decide +kernel
private theorem row2953ok : ∀ s : OrbitMatrix.Shift, Good 2953 s := by decide +kernel
private theorem row2954ok : ∀ s : OrbitMatrix.Shift, Good 2954 s := by decide +kernel
private theorem row2955ok : ∀ s : OrbitMatrix.Shift, Good 2955 s := by decide +kernel
private theorem row2956ok : ∀ s : OrbitMatrix.Shift, Good 2956 s := by decide +kernel
private theorem row2957ok : ∀ s : OrbitMatrix.Shift, Good 2957 s := by decide +kernel
private theorem row2958ok : ∀ s : OrbitMatrix.Shift, Good 2958 s := by decide +kernel
private theorem row2959ok : ∀ s : OrbitMatrix.Shift, Good 2959 s := by decide +kernel
theorem check2944 : ∀ i, 2944 ≤ i → i < 2960 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2944ok) (singleton row2945ok)) (joinRanges (singleton row2946ok) (singleton row2947ok))) (joinRanges (joinRanges (singleton row2948ok) (singleton row2949ok)) (joinRanges (singleton row2950ok) (singleton row2951ok)))) (joinRanges (joinRanges (joinRanges (singleton row2952ok) (singleton row2953ok)) (joinRanges (singleton row2954ok) (singleton row2955ok))) (joinRanges (joinRanges (singleton row2956ok) (singleton row2957ok)) (joinRanges (singleton row2958ok) (singleton row2959ok)))))
end Folkman.Solution.RoundTwo.Record
