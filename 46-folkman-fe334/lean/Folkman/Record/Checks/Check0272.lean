import Folkman.Record.Checks.Check0176
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row272ok : ∀ s : OrbitMatrix.Shift, Good 272 s := by decide +kernel
private theorem row273ok : ∀ s : OrbitMatrix.Shift, Good 273 s := by decide +kernel
private theorem row274ok : ∀ s : OrbitMatrix.Shift, Good 274 s := by decide +kernel
private theorem row275ok : ∀ s : OrbitMatrix.Shift, Good 275 s := by decide +kernel
private theorem row276ok : ∀ s : OrbitMatrix.Shift, Good 276 s := by decide +kernel
private theorem row277ok : ∀ s : OrbitMatrix.Shift, Good 277 s := by decide +kernel
private theorem row278ok : ∀ s : OrbitMatrix.Shift, Good 278 s := by decide +kernel
private theorem row279ok : ∀ s : OrbitMatrix.Shift, Good 279 s := by decide +kernel
private theorem row280ok : ∀ s : OrbitMatrix.Shift, Good 280 s := by decide +kernel
private theorem row281ok : ∀ s : OrbitMatrix.Shift, Good 281 s := by decide +kernel
private theorem row282ok : ∀ s : OrbitMatrix.Shift, Good 282 s := by decide +kernel
private theorem row283ok : ∀ s : OrbitMatrix.Shift, Good 283 s := by decide +kernel
private theorem row284ok : ∀ s : OrbitMatrix.Shift, Good 284 s := by decide +kernel
private theorem row285ok : ∀ s : OrbitMatrix.Shift, Good 285 s := by decide +kernel
private theorem row286ok : ∀ s : OrbitMatrix.Shift, Good 286 s := by decide +kernel
private theorem row287ok : ∀ s : OrbitMatrix.Shift, Good 287 s := by decide +kernel
theorem check272 : ∀ i, 272 ≤ i → i < 288 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row272ok) (singleton row273ok)) (joinRanges (singleton row274ok) (singleton row275ok))) (joinRanges (joinRanges (singleton row276ok) (singleton row277ok)) (joinRanges (singleton row278ok) (singleton row279ok)))) (joinRanges (joinRanges (joinRanges (singleton row280ok) (singleton row281ok)) (joinRanges (singleton row282ok) (singleton row283ok))) (joinRanges (joinRanges (singleton row284ok) (singleton row285ok)) (joinRanges (singleton row286ok) (singleton row287ok)))))
end Folkman.Solution.RoundTwo.Record
