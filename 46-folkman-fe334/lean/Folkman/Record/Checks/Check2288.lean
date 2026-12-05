import Folkman.Record.Checks.Check2192
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2288ok : ∀ s : OrbitMatrix.Shift, Good 2288 s := by decide +kernel
private theorem row2289ok : ∀ s : OrbitMatrix.Shift, Good 2289 s := by decide +kernel
private theorem row2290ok : ∀ s : OrbitMatrix.Shift, Good 2290 s := by decide +kernel
private theorem row2291ok : ∀ s : OrbitMatrix.Shift, Good 2291 s := by decide +kernel
private theorem row2292ok : ∀ s : OrbitMatrix.Shift, Good 2292 s := by decide +kernel
private theorem row2293ok : ∀ s : OrbitMatrix.Shift, Good 2293 s := by decide +kernel
private theorem row2294ok : ∀ s : OrbitMatrix.Shift, Good 2294 s := by decide +kernel
private theorem row2295ok : ∀ s : OrbitMatrix.Shift, Good 2295 s := by decide +kernel
private theorem row2296ok : ∀ s : OrbitMatrix.Shift, Good 2296 s := by decide +kernel
private theorem row2297ok : ∀ s : OrbitMatrix.Shift, Good 2297 s := by decide +kernel
private theorem row2298ok : ∀ s : OrbitMatrix.Shift, Good 2298 s := by decide +kernel
private theorem row2299ok : ∀ s : OrbitMatrix.Shift, Good 2299 s := by decide +kernel
private theorem row2300ok : ∀ s : OrbitMatrix.Shift, Good 2300 s := by decide +kernel
private theorem row2301ok : ∀ s : OrbitMatrix.Shift, Good 2301 s := by decide +kernel
private theorem row2302ok : ∀ s : OrbitMatrix.Shift, Good 2302 s := by decide +kernel
private theorem row2303ok : ∀ s : OrbitMatrix.Shift, Good 2303 s := by decide +kernel
theorem check2288 : ∀ i, 2288 ≤ i → i < 2304 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2288ok) (singleton row2289ok)) (joinRanges (singleton row2290ok) (singleton row2291ok))) (joinRanges (joinRanges (singleton row2292ok) (singleton row2293ok)) (joinRanges (singleton row2294ok) (singleton row2295ok)))) (joinRanges (joinRanges (joinRanges (singleton row2296ok) (singleton row2297ok)) (joinRanges (singleton row2298ok) (singleton row2299ok))) (joinRanges (joinRanges (singleton row2300ok) (singleton row2301ok)) (joinRanges (singleton row2302ok) (singleton row2303ok)))))
end Folkman.Solution.RoundTwo.Record
