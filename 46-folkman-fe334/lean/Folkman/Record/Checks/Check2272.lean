import Folkman.Record.Checks.Check2176
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2272ok : ∀ s : OrbitMatrix.Shift, Good 2272 s := by decide +kernel
private theorem row2273ok : ∀ s : OrbitMatrix.Shift, Good 2273 s := by decide +kernel
private theorem row2274ok : ∀ s : OrbitMatrix.Shift, Good 2274 s := by decide +kernel
private theorem row2275ok : ∀ s : OrbitMatrix.Shift, Good 2275 s := by decide +kernel
private theorem row2276ok : ∀ s : OrbitMatrix.Shift, Good 2276 s := by decide +kernel
private theorem row2277ok : ∀ s : OrbitMatrix.Shift, Good 2277 s := by decide +kernel
private theorem row2278ok : ∀ s : OrbitMatrix.Shift, Good 2278 s := by decide +kernel
private theorem row2279ok : ∀ s : OrbitMatrix.Shift, Good 2279 s := by decide +kernel
private theorem row2280ok : ∀ s : OrbitMatrix.Shift, Good 2280 s := by decide +kernel
private theorem row2281ok : ∀ s : OrbitMatrix.Shift, Good 2281 s := by decide +kernel
private theorem row2282ok : ∀ s : OrbitMatrix.Shift, Good 2282 s := by decide +kernel
private theorem row2283ok : ∀ s : OrbitMatrix.Shift, Good 2283 s := by decide +kernel
private theorem row2284ok : ∀ s : OrbitMatrix.Shift, Good 2284 s := by decide +kernel
private theorem row2285ok : ∀ s : OrbitMatrix.Shift, Good 2285 s := by decide +kernel
private theorem row2286ok : ∀ s : OrbitMatrix.Shift, Good 2286 s := by decide +kernel
private theorem row2287ok : ∀ s : OrbitMatrix.Shift, Good 2287 s := by decide +kernel
theorem check2272 : ∀ i, 2272 ≤ i → i < 2288 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2272ok) (singleton row2273ok)) (joinRanges (singleton row2274ok) (singleton row2275ok))) (joinRanges (joinRanges (singleton row2276ok) (singleton row2277ok)) (joinRanges (singleton row2278ok) (singleton row2279ok)))) (joinRanges (joinRanges (joinRanges (singleton row2280ok) (singleton row2281ok)) (joinRanges (singleton row2282ok) (singleton row2283ok))) (joinRanges (joinRanges (singleton row2284ok) (singleton row2285ok)) (joinRanges (singleton row2286ok) (singleton row2287ok)))))
end Folkman.Solution.RoundTwo.Record
