import Folkman.Record.Checks.Check1200
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1296ok : ∀ s : OrbitMatrix.Shift, Good 1296 s := by decide +kernel
private theorem row1297ok : ∀ s : OrbitMatrix.Shift, Good 1297 s := by decide +kernel
private theorem row1298ok : ∀ s : OrbitMatrix.Shift, Good 1298 s := by decide +kernel
private theorem row1299ok : ∀ s : OrbitMatrix.Shift, Good 1299 s := by decide +kernel
private theorem row1300ok : ∀ s : OrbitMatrix.Shift, Good 1300 s := by decide +kernel
private theorem row1301ok : ∀ s : OrbitMatrix.Shift, Good 1301 s := by decide +kernel
private theorem row1302ok : ∀ s : OrbitMatrix.Shift, Good 1302 s := by decide +kernel
private theorem row1303ok : ∀ s : OrbitMatrix.Shift, Good 1303 s := by decide +kernel
private theorem row1304ok : ∀ s : OrbitMatrix.Shift, Good 1304 s := by decide +kernel
private theorem row1305ok : ∀ s : OrbitMatrix.Shift, Good 1305 s := by decide +kernel
private theorem row1306ok : ∀ s : OrbitMatrix.Shift, Good 1306 s := by decide +kernel
private theorem row1307ok : ∀ s : OrbitMatrix.Shift, Good 1307 s := by decide +kernel
private theorem row1308ok : ∀ s : OrbitMatrix.Shift, Good 1308 s := by decide +kernel
private theorem row1309ok : ∀ s : OrbitMatrix.Shift, Good 1309 s := by decide +kernel
private theorem row1310ok : ∀ s : OrbitMatrix.Shift, Good 1310 s := by decide +kernel
private theorem row1311ok : ∀ s : OrbitMatrix.Shift, Good 1311 s := by decide +kernel
theorem check1296 : ∀ i, 1296 ≤ i → i < 1312 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1296ok) (singleton row1297ok)) (joinRanges (singleton row1298ok) (singleton row1299ok))) (joinRanges (joinRanges (singleton row1300ok) (singleton row1301ok)) (joinRanges (singleton row1302ok) (singleton row1303ok)))) (joinRanges (joinRanges (joinRanges (singleton row1304ok) (singleton row1305ok)) (joinRanges (singleton row1306ok) (singleton row1307ok))) (joinRanges (joinRanges (singleton row1308ok) (singleton row1309ok)) (joinRanges (singleton row1310ok) (singleton row1311ok)))))
end Folkman.Solution.RoundTwo.Record
