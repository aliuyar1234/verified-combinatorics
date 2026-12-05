import Folkman.Record.Checks.Check1232
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1328ok : ∀ s : OrbitMatrix.Shift, Good 1328 s := by decide +kernel
private theorem row1329ok : ∀ s : OrbitMatrix.Shift, Good 1329 s := by decide +kernel
private theorem row1330ok : ∀ s : OrbitMatrix.Shift, Good 1330 s := by decide +kernel
private theorem row1331ok : ∀ s : OrbitMatrix.Shift, Good 1331 s := by decide +kernel
private theorem row1332ok : ∀ s : OrbitMatrix.Shift, Good 1332 s := by decide +kernel
private theorem row1333ok : ∀ s : OrbitMatrix.Shift, Good 1333 s := by decide +kernel
private theorem row1334ok : ∀ s : OrbitMatrix.Shift, Good 1334 s := by decide +kernel
private theorem row1335ok : ∀ s : OrbitMatrix.Shift, Good 1335 s := by decide +kernel
private theorem row1336ok : ∀ s : OrbitMatrix.Shift, Good 1336 s := by decide +kernel
private theorem row1337ok : ∀ s : OrbitMatrix.Shift, Good 1337 s := by decide +kernel
private theorem row1338ok : ∀ s : OrbitMatrix.Shift, Good 1338 s := by decide +kernel
private theorem row1339ok : ∀ s : OrbitMatrix.Shift, Good 1339 s := by decide +kernel
private theorem row1340ok : ∀ s : OrbitMatrix.Shift, Good 1340 s := by decide +kernel
private theorem row1341ok : ∀ s : OrbitMatrix.Shift, Good 1341 s := by decide +kernel
private theorem row1342ok : ∀ s : OrbitMatrix.Shift, Good 1342 s := by decide +kernel
private theorem row1343ok : ∀ s : OrbitMatrix.Shift, Good 1343 s := by decide +kernel
theorem check1328 : ∀ i, 1328 ≤ i → i < 1344 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1328ok) (singleton row1329ok)) (joinRanges (singleton row1330ok) (singleton row1331ok))) (joinRanges (joinRanges (singleton row1332ok) (singleton row1333ok)) (joinRanges (singleton row1334ok) (singleton row1335ok)))) (joinRanges (joinRanges (joinRanges (singleton row1336ok) (singleton row1337ok)) (joinRanges (singleton row1338ok) (singleton row1339ok))) (joinRanges (joinRanges (singleton row1340ok) (singleton row1341ok)) (joinRanges (singleton row1342ok) (singleton row1343ok)))))
end Folkman.Solution.RoundTwo.Record
