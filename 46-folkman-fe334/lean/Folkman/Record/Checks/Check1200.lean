import Folkman.Record.Checks.Check1104
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1200ok : ∀ s : OrbitMatrix.Shift, Good 1200 s := by decide +kernel
private theorem row1201ok : ∀ s : OrbitMatrix.Shift, Good 1201 s := by decide +kernel
private theorem row1202ok : ∀ s : OrbitMatrix.Shift, Good 1202 s := by decide +kernel
private theorem row1203ok : ∀ s : OrbitMatrix.Shift, Good 1203 s := by decide +kernel
private theorem row1204ok : ∀ s : OrbitMatrix.Shift, Good 1204 s := by decide +kernel
private theorem row1205ok : ∀ s : OrbitMatrix.Shift, Good 1205 s := by decide +kernel
private theorem row1206ok : ∀ s : OrbitMatrix.Shift, Good 1206 s := by decide +kernel
private theorem row1207ok : ∀ s : OrbitMatrix.Shift, Good 1207 s := by decide +kernel
private theorem row1208ok : ∀ s : OrbitMatrix.Shift, Good 1208 s := by decide +kernel
private theorem row1209ok : ∀ s : OrbitMatrix.Shift, Good 1209 s := by decide +kernel
private theorem row1210ok : ∀ s : OrbitMatrix.Shift, Good 1210 s := by decide +kernel
private theorem row1211ok : ∀ s : OrbitMatrix.Shift, Good 1211 s := by decide +kernel
private theorem row1212ok : ∀ s : OrbitMatrix.Shift, Good 1212 s := by decide +kernel
private theorem row1213ok : ∀ s : OrbitMatrix.Shift, Good 1213 s := by decide +kernel
private theorem row1214ok : ∀ s : OrbitMatrix.Shift, Good 1214 s := by decide +kernel
private theorem row1215ok : ∀ s : OrbitMatrix.Shift, Good 1215 s := by decide +kernel
theorem check1200 : ∀ i, 1200 ≤ i → i < 1216 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1200ok) (singleton row1201ok)) (joinRanges (singleton row1202ok) (singleton row1203ok))) (joinRanges (joinRanges (singleton row1204ok) (singleton row1205ok)) (joinRanges (singleton row1206ok) (singleton row1207ok)))) (joinRanges (joinRanges (joinRanges (singleton row1208ok) (singleton row1209ok)) (joinRanges (singleton row1210ok) (singleton row1211ok))) (joinRanges (joinRanges (singleton row1212ok) (singleton row1213ok)) (joinRanges (singleton row1214ok) (singleton row1215ok)))))
end Folkman.Solution.RoundTwo.Record
