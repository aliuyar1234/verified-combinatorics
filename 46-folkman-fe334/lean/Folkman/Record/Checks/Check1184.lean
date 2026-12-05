import Folkman.Record.Checks.Check1088
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1184ok : ∀ s : OrbitMatrix.Shift, Good 1184 s := by decide +kernel
private theorem row1185ok : ∀ s : OrbitMatrix.Shift, Good 1185 s := by decide +kernel
private theorem row1186ok : ∀ s : OrbitMatrix.Shift, Good 1186 s := by decide +kernel
private theorem row1187ok : ∀ s : OrbitMatrix.Shift, Good 1187 s := by decide +kernel
private theorem row1188ok : ∀ s : OrbitMatrix.Shift, Good 1188 s := by decide +kernel
private theorem row1189ok : ∀ s : OrbitMatrix.Shift, Good 1189 s := by decide +kernel
private theorem row1190ok : ∀ s : OrbitMatrix.Shift, Good 1190 s := by decide +kernel
private theorem row1191ok : ∀ s : OrbitMatrix.Shift, Good 1191 s := by decide +kernel
private theorem row1192ok : ∀ s : OrbitMatrix.Shift, Good 1192 s := by decide +kernel
private theorem row1193ok : ∀ s : OrbitMatrix.Shift, Good 1193 s := by decide +kernel
private theorem row1194ok : ∀ s : OrbitMatrix.Shift, Good 1194 s := by decide +kernel
private theorem row1195ok : ∀ s : OrbitMatrix.Shift, Good 1195 s := by decide +kernel
private theorem row1196ok : ∀ s : OrbitMatrix.Shift, Good 1196 s := by decide +kernel
private theorem row1197ok : ∀ s : OrbitMatrix.Shift, Good 1197 s := by decide +kernel
private theorem row1198ok : ∀ s : OrbitMatrix.Shift, Good 1198 s := by decide +kernel
private theorem row1199ok : ∀ s : OrbitMatrix.Shift, Good 1199 s := by decide +kernel
theorem check1184 : ∀ i, 1184 ≤ i → i < 1200 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1184ok) (singleton row1185ok)) (joinRanges (singleton row1186ok) (singleton row1187ok))) (joinRanges (joinRanges (singleton row1188ok) (singleton row1189ok)) (joinRanges (singleton row1190ok) (singleton row1191ok)))) (joinRanges (joinRanges (joinRanges (singleton row1192ok) (singleton row1193ok)) (joinRanges (singleton row1194ok) (singleton row1195ok))) (joinRanges (joinRanges (singleton row1196ok) (singleton row1197ok)) (joinRanges (singleton row1198ok) (singleton row1199ok)))))
end Folkman.Solution.RoundTwo.Record
