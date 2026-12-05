import Folkman.Record.Checks.Check0960
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1056ok : ∀ s : OrbitMatrix.Shift, Good 1056 s := by decide +kernel
private theorem row1057ok : ∀ s : OrbitMatrix.Shift, Good 1057 s := by decide +kernel
private theorem row1058ok : ∀ s : OrbitMatrix.Shift, Good 1058 s := by decide +kernel
private theorem row1059ok : ∀ s : OrbitMatrix.Shift, Good 1059 s := by decide +kernel
private theorem row1060ok : ∀ s : OrbitMatrix.Shift, Good 1060 s := by decide +kernel
private theorem row1061ok : ∀ s : OrbitMatrix.Shift, Good 1061 s := by decide +kernel
private theorem row1062ok : ∀ s : OrbitMatrix.Shift, Good 1062 s := by decide +kernel
private theorem row1063ok : ∀ s : OrbitMatrix.Shift, Good 1063 s := by decide +kernel
private theorem row1064ok : ∀ s : OrbitMatrix.Shift, Good 1064 s := by decide +kernel
private theorem row1065ok : ∀ s : OrbitMatrix.Shift, Good 1065 s := by decide +kernel
private theorem row1066ok : ∀ s : OrbitMatrix.Shift, Good 1066 s := by decide +kernel
private theorem row1067ok : ∀ s : OrbitMatrix.Shift, Good 1067 s := by decide +kernel
private theorem row1068ok : ∀ s : OrbitMatrix.Shift, Good 1068 s := by decide +kernel
private theorem row1069ok : ∀ s : OrbitMatrix.Shift, Good 1069 s := by decide +kernel
private theorem row1070ok : ∀ s : OrbitMatrix.Shift, Good 1070 s := by decide +kernel
private theorem row1071ok : ∀ s : OrbitMatrix.Shift, Good 1071 s := by decide +kernel
theorem check1056 : ∀ i, 1056 ≤ i → i < 1072 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1056ok) (singleton row1057ok)) (joinRanges (singleton row1058ok) (singleton row1059ok))) (joinRanges (joinRanges (singleton row1060ok) (singleton row1061ok)) (joinRanges (singleton row1062ok) (singleton row1063ok)))) (joinRanges (joinRanges (joinRanges (singleton row1064ok) (singleton row1065ok)) (joinRanges (singleton row1066ok) (singleton row1067ok))) (joinRanges (joinRanges (singleton row1068ok) (singleton row1069ok)) (joinRanges (singleton row1070ok) (singleton row1071ok)))))
end Folkman.Solution.RoundTwo.Record
