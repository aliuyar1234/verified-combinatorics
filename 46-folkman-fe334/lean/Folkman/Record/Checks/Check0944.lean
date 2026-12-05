import Folkman.Record.Checks.Check0848
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row944ok : ∀ s : OrbitMatrix.Shift, Good 944 s := by decide +kernel
private theorem row945ok : ∀ s : OrbitMatrix.Shift, Good 945 s := by decide +kernel
private theorem row946ok : ∀ s : OrbitMatrix.Shift, Good 946 s := by decide +kernel
private theorem row947ok : ∀ s : OrbitMatrix.Shift, Good 947 s := by decide +kernel
private theorem row948ok : ∀ s : OrbitMatrix.Shift, Good 948 s := by decide +kernel
private theorem row949ok : ∀ s : OrbitMatrix.Shift, Good 949 s := by decide +kernel
private theorem row950ok : ∀ s : OrbitMatrix.Shift, Good 950 s := by decide +kernel
private theorem row951ok : ∀ s : OrbitMatrix.Shift, Good 951 s := by decide +kernel
private theorem row952ok : ∀ s : OrbitMatrix.Shift, Good 952 s := by decide +kernel
private theorem row953ok : ∀ s : OrbitMatrix.Shift, Good 953 s := by decide +kernel
private theorem row954ok : ∀ s : OrbitMatrix.Shift, Good 954 s := by decide +kernel
private theorem row955ok : ∀ s : OrbitMatrix.Shift, Good 955 s := by decide +kernel
private theorem row956ok : ∀ s : OrbitMatrix.Shift, Good 956 s := by decide +kernel
private theorem row957ok : ∀ s : OrbitMatrix.Shift, Good 957 s := by decide +kernel
private theorem row958ok : ∀ s : OrbitMatrix.Shift, Good 958 s := by decide +kernel
private theorem row959ok : ∀ s : OrbitMatrix.Shift, Good 959 s := by decide +kernel
theorem check944 : ∀ i, 944 ≤ i → i < 960 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row944ok) (singleton row945ok)) (joinRanges (singleton row946ok) (singleton row947ok))) (joinRanges (joinRanges (singleton row948ok) (singleton row949ok)) (joinRanges (singleton row950ok) (singleton row951ok)))) (joinRanges (joinRanges (joinRanges (singleton row952ok) (singleton row953ok)) (joinRanges (singleton row954ok) (singleton row955ok))) (joinRanges (joinRanges (singleton row956ok) (singleton row957ok)) (joinRanges (singleton row958ok) (singleton row959ok)))))
end Folkman.Solution.RoundTwo.Record
