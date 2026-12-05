import Folkman.Record.Checks.Check0944
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1040ok : ∀ s : OrbitMatrix.Shift, Good 1040 s := by decide +kernel
private theorem row1041ok : ∀ s : OrbitMatrix.Shift, Good 1041 s := by decide +kernel
private theorem row1042ok : ∀ s : OrbitMatrix.Shift, Good 1042 s := by decide +kernel
private theorem row1043ok : ∀ s : OrbitMatrix.Shift, Good 1043 s := by decide +kernel
private theorem row1044ok : ∀ s : OrbitMatrix.Shift, Good 1044 s := by decide +kernel
private theorem row1045ok : ∀ s : OrbitMatrix.Shift, Good 1045 s := by decide +kernel
private theorem row1046ok : ∀ s : OrbitMatrix.Shift, Good 1046 s := by decide +kernel
private theorem row1047ok : ∀ s : OrbitMatrix.Shift, Good 1047 s := by decide +kernel
private theorem row1048ok : ∀ s : OrbitMatrix.Shift, Good 1048 s := by decide +kernel
private theorem row1049ok : ∀ s : OrbitMatrix.Shift, Good 1049 s := by decide +kernel
private theorem row1050ok : ∀ s : OrbitMatrix.Shift, Good 1050 s := by decide +kernel
private theorem row1051ok : ∀ s : OrbitMatrix.Shift, Good 1051 s := by decide +kernel
private theorem row1052ok : ∀ s : OrbitMatrix.Shift, Good 1052 s := by decide +kernel
private theorem row1053ok : ∀ s : OrbitMatrix.Shift, Good 1053 s := by decide +kernel
private theorem row1054ok : ∀ s : OrbitMatrix.Shift, Good 1054 s := by decide +kernel
private theorem row1055ok : ∀ s : OrbitMatrix.Shift, Good 1055 s := by decide +kernel
theorem check1040 : ∀ i, 1040 ≤ i → i < 1056 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1040ok) (singleton row1041ok)) (joinRanges (singleton row1042ok) (singleton row1043ok))) (joinRanges (joinRanges (singleton row1044ok) (singleton row1045ok)) (joinRanges (singleton row1046ok) (singleton row1047ok)))) (joinRanges (joinRanges (joinRanges (singleton row1048ok) (singleton row1049ok)) (joinRanges (singleton row1050ok) (singleton row1051ok))) (joinRanges (joinRanges (singleton row1052ok) (singleton row1053ok)) (joinRanges (singleton row1054ok) (singleton row1055ok)))))
end Folkman.Solution.RoundTwo.Record
