import Folkman.Record.Checks.Check1056
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1152ok : ∀ s : OrbitMatrix.Shift, Good 1152 s := by decide +kernel
private theorem row1153ok : ∀ s : OrbitMatrix.Shift, Good 1153 s := by decide +kernel
private theorem row1154ok : ∀ s : OrbitMatrix.Shift, Good 1154 s := by decide +kernel
private theorem row1155ok : ∀ s : OrbitMatrix.Shift, Good 1155 s := by decide +kernel
private theorem row1156ok : ∀ s : OrbitMatrix.Shift, Good 1156 s := by decide +kernel
private theorem row1157ok : ∀ s : OrbitMatrix.Shift, Good 1157 s := by decide +kernel
private theorem row1158ok : ∀ s : OrbitMatrix.Shift, Good 1158 s := by decide +kernel
private theorem row1159ok : ∀ s : OrbitMatrix.Shift, Good 1159 s := by decide +kernel
private theorem row1160ok : ∀ s : OrbitMatrix.Shift, Good 1160 s := by decide +kernel
private theorem row1161ok : ∀ s : OrbitMatrix.Shift, Good 1161 s := by decide +kernel
private theorem row1162ok : ∀ s : OrbitMatrix.Shift, Good 1162 s := by decide +kernel
private theorem row1163ok : ∀ s : OrbitMatrix.Shift, Good 1163 s := by decide +kernel
private theorem row1164ok : ∀ s : OrbitMatrix.Shift, Good 1164 s := by decide +kernel
private theorem row1165ok : ∀ s : OrbitMatrix.Shift, Good 1165 s := by decide +kernel
private theorem row1166ok : ∀ s : OrbitMatrix.Shift, Good 1166 s := by decide +kernel
private theorem row1167ok : ∀ s : OrbitMatrix.Shift, Good 1167 s := by decide +kernel
theorem check1152 : ∀ i, 1152 ≤ i → i < 1168 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1152ok) (singleton row1153ok)) (joinRanges (singleton row1154ok) (singleton row1155ok))) (joinRanges (joinRanges (singleton row1156ok) (singleton row1157ok)) (joinRanges (singleton row1158ok) (singleton row1159ok)))) (joinRanges (joinRanges (joinRanges (singleton row1160ok) (singleton row1161ok)) (joinRanges (singleton row1162ok) (singleton row1163ok))) (joinRanges (joinRanges (singleton row1164ok) (singleton row1165ok)) (joinRanges (singleton row1166ok) (singleton row1167ok)))))
end Folkman.Solution.RoundTwo.Record
