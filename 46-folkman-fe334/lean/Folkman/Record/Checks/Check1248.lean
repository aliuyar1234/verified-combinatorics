import Folkman.Record.Checks.Check1152
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1248ok : ∀ s : OrbitMatrix.Shift, Good 1248 s := by decide +kernel
private theorem row1249ok : ∀ s : OrbitMatrix.Shift, Good 1249 s := by decide +kernel
private theorem row1250ok : ∀ s : OrbitMatrix.Shift, Good 1250 s := by decide +kernel
private theorem row1251ok : ∀ s : OrbitMatrix.Shift, Good 1251 s := by decide +kernel
private theorem row1252ok : ∀ s : OrbitMatrix.Shift, Good 1252 s := by decide +kernel
private theorem row1253ok : ∀ s : OrbitMatrix.Shift, Good 1253 s := by decide +kernel
private theorem row1254ok : ∀ s : OrbitMatrix.Shift, Good 1254 s := by decide +kernel
private theorem row1255ok : ∀ s : OrbitMatrix.Shift, Good 1255 s := by decide +kernel
private theorem row1256ok : ∀ s : OrbitMatrix.Shift, Good 1256 s := by decide +kernel
private theorem row1257ok : ∀ s : OrbitMatrix.Shift, Good 1257 s := by decide +kernel
private theorem row1258ok : ∀ s : OrbitMatrix.Shift, Good 1258 s := by decide +kernel
private theorem row1259ok : ∀ s : OrbitMatrix.Shift, Good 1259 s := by decide +kernel
private theorem row1260ok : ∀ s : OrbitMatrix.Shift, Good 1260 s := by decide +kernel
private theorem row1261ok : ∀ s : OrbitMatrix.Shift, Good 1261 s := by decide +kernel
private theorem row1262ok : ∀ s : OrbitMatrix.Shift, Good 1262 s := by decide +kernel
private theorem row1263ok : ∀ s : OrbitMatrix.Shift, Good 1263 s := by decide +kernel
theorem check1248 : ∀ i, 1248 ≤ i → i < 1264 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1248ok) (singleton row1249ok)) (joinRanges (singleton row1250ok) (singleton row1251ok))) (joinRanges (joinRanges (singleton row1252ok) (singleton row1253ok)) (joinRanges (singleton row1254ok) (singleton row1255ok)))) (joinRanges (joinRanges (joinRanges (singleton row1256ok) (singleton row1257ok)) (joinRanges (singleton row1258ok) (singleton row1259ok))) (joinRanges (joinRanges (singleton row1260ok) (singleton row1261ok)) (joinRanges (singleton row1262ok) (singleton row1263ok)))))
end Folkman.Solution.RoundTwo.Record
