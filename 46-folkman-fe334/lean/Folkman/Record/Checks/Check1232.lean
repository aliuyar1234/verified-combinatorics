import Folkman.Record.Checks.Check1136
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1232ok : ∀ s : OrbitMatrix.Shift, Good 1232 s := by decide +kernel
private theorem row1233ok : ∀ s : OrbitMatrix.Shift, Good 1233 s := by decide +kernel
private theorem row1234ok : ∀ s : OrbitMatrix.Shift, Good 1234 s := by decide +kernel
private theorem row1235ok : ∀ s : OrbitMatrix.Shift, Good 1235 s := by decide +kernel
private theorem row1236ok : ∀ s : OrbitMatrix.Shift, Good 1236 s := by decide +kernel
private theorem row1237ok : ∀ s : OrbitMatrix.Shift, Good 1237 s := by decide +kernel
private theorem row1238ok : ∀ s : OrbitMatrix.Shift, Good 1238 s := by decide +kernel
private theorem row1239ok : ∀ s : OrbitMatrix.Shift, Good 1239 s := by decide +kernel
private theorem row1240ok : ∀ s : OrbitMatrix.Shift, Good 1240 s := by decide +kernel
private theorem row1241ok : ∀ s : OrbitMatrix.Shift, Good 1241 s := by decide +kernel
private theorem row1242ok : ∀ s : OrbitMatrix.Shift, Good 1242 s := by decide +kernel
private theorem row1243ok : ∀ s : OrbitMatrix.Shift, Good 1243 s := by decide +kernel
private theorem row1244ok : ∀ s : OrbitMatrix.Shift, Good 1244 s := by decide +kernel
private theorem row1245ok : ∀ s : OrbitMatrix.Shift, Good 1245 s := by decide +kernel
private theorem row1246ok : ∀ s : OrbitMatrix.Shift, Good 1246 s := by decide +kernel
private theorem row1247ok : ∀ s : OrbitMatrix.Shift, Good 1247 s := by decide +kernel
theorem check1232 : ∀ i, 1232 ≤ i → i < 1248 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1232ok) (singleton row1233ok)) (joinRanges (singleton row1234ok) (singleton row1235ok))) (joinRanges (joinRanges (singleton row1236ok) (singleton row1237ok)) (joinRanges (singleton row1238ok) (singleton row1239ok)))) (joinRanges (joinRanges (joinRanges (singleton row1240ok) (singleton row1241ok)) (joinRanges (singleton row1242ok) (singleton row1243ok))) (joinRanges (joinRanges (singleton row1244ok) (singleton row1245ok)) (joinRanges (singleton row1246ok) (singleton row1247ok)))))
end Folkman.Solution.RoundTwo.Record
