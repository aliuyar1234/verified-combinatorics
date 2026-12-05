import Folkman.Record.Checks.Check0976
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1072ok : ∀ s : OrbitMatrix.Shift, Good 1072 s := by decide +kernel
private theorem row1073ok : ∀ s : OrbitMatrix.Shift, Good 1073 s := by decide +kernel
private theorem row1074ok : ∀ s : OrbitMatrix.Shift, Good 1074 s := by decide +kernel
private theorem row1075ok : ∀ s : OrbitMatrix.Shift, Good 1075 s := by decide +kernel
private theorem row1076ok : ∀ s : OrbitMatrix.Shift, Good 1076 s := by decide +kernel
private theorem row1077ok : ∀ s : OrbitMatrix.Shift, Good 1077 s := by decide +kernel
private theorem row1078ok : ∀ s : OrbitMatrix.Shift, Good 1078 s := by decide +kernel
private theorem row1079ok : ∀ s : OrbitMatrix.Shift, Good 1079 s := by decide +kernel
private theorem row1080ok : ∀ s : OrbitMatrix.Shift, Good 1080 s := by decide +kernel
private theorem row1081ok : ∀ s : OrbitMatrix.Shift, Good 1081 s := by decide +kernel
private theorem row1082ok : ∀ s : OrbitMatrix.Shift, Good 1082 s := by decide +kernel
private theorem row1083ok : ∀ s : OrbitMatrix.Shift, Good 1083 s := by decide +kernel
private theorem row1084ok : ∀ s : OrbitMatrix.Shift, Good 1084 s := by decide +kernel
private theorem row1085ok : ∀ s : OrbitMatrix.Shift, Good 1085 s := by decide +kernel
private theorem row1086ok : ∀ s : OrbitMatrix.Shift, Good 1086 s := by decide +kernel
private theorem row1087ok : ∀ s : OrbitMatrix.Shift, Good 1087 s := by decide +kernel
theorem check1072 : ∀ i, 1072 ≤ i → i < 1088 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1072ok) (singleton row1073ok)) (joinRanges (singleton row1074ok) (singleton row1075ok))) (joinRanges (joinRanges (singleton row1076ok) (singleton row1077ok)) (joinRanges (singleton row1078ok) (singleton row1079ok)))) (joinRanges (joinRanges (joinRanges (singleton row1080ok) (singleton row1081ok)) (joinRanges (singleton row1082ok) (singleton row1083ok))) (joinRanges (joinRanges (singleton row1084ok) (singleton row1085ok)) (joinRanges (singleton row1086ok) (singleton row1087ok)))))
end Folkman.Solution.RoundTwo.Record
