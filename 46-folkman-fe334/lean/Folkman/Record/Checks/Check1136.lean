import Folkman.Record.Checks.Check1040
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1136ok : ∀ s : OrbitMatrix.Shift, Good 1136 s := by decide +kernel
private theorem row1137ok : ∀ s : OrbitMatrix.Shift, Good 1137 s := by decide +kernel
private theorem row1138ok : ∀ s : OrbitMatrix.Shift, Good 1138 s := by decide +kernel
private theorem row1139ok : ∀ s : OrbitMatrix.Shift, Good 1139 s := by decide +kernel
private theorem row1140ok : ∀ s : OrbitMatrix.Shift, Good 1140 s := by decide +kernel
private theorem row1141ok : ∀ s : OrbitMatrix.Shift, Good 1141 s := by decide +kernel
private theorem row1142ok : ∀ s : OrbitMatrix.Shift, Good 1142 s := by decide +kernel
private theorem row1143ok : ∀ s : OrbitMatrix.Shift, Good 1143 s := by decide +kernel
private theorem row1144ok : ∀ s : OrbitMatrix.Shift, Good 1144 s := by decide +kernel
private theorem row1145ok : ∀ s : OrbitMatrix.Shift, Good 1145 s := by decide +kernel
private theorem row1146ok : ∀ s : OrbitMatrix.Shift, Good 1146 s := by decide +kernel
private theorem row1147ok : ∀ s : OrbitMatrix.Shift, Good 1147 s := by decide +kernel
private theorem row1148ok : ∀ s : OrbitMatrix.Shift, Good 1148 s := by decide +kernel
private theorem row1149ok : ∀ s : OrbitMatrix.Shift, Good 1149 s := by decide +kernel
private theorem row1150ok : ∀ s : OrbitMatrix.Shift, Good 1150 s := by decide +kernel
private theorem row1151ok : ∀ s : OrbitMatrix.Shift, Good 1151 s := by decide +kernel
theorem check1136 : ∀ i, 1136 ≤ i → i < 1152 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1136ok) (singleton row1137ok)) (joinRanges (singleton row1138ok) (singleton row1139ok))) (joinRanges (joinRanges (singleton row1140ok) (singleton row1141ok)) (joinRanges (singleton row1142ok) (singleton row1143ok)))) (joinRanges (joinRanges (joinRanges (singleton row1144ok) (singleton row1145ok)) (joinRanges (singleton row1146ok) (singleton row1147ok))) (joinRanges (joinRanges (singleton row1148ok) (singleton row1149ok)) (joinRanges (singleton row1150ok) (singleton row1151ok)))))
end Folkman.Solution.RoundTwo.Record
