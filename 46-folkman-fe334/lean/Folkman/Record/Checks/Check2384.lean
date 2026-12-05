import Folkman.Record.Checks.Check2288
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2384ok : ∀ s : OrbitMatrix.Shift, Good 2384 s := by decide +kernel
private theorem row2385ok : ∀ s : OrbitMatrix.Shift, Good 2385 s := by decide +kernel
private theorem row2386ok : ∀ s : OrbitMatrix.Shift, Good 2386 s := by decide +kernel
private theorem row2387ok : ∀ s : OrbitMatrix.Shift, Good 2387 s := by decide +kernel
private theorem row2388ok : ∀ s : OrbitMatrix.Shift, Good 2388 s := by decide +kernel
private theorem row2389ok : ∀ s : OrbitMatrix.Shift, Good 2389 s := by decide +kernel
private theorem row2390ok : ∀ s : OrbitMatrix.Shift, Good 2390 s := by decide +kernel
private theorem row2391ok : ∀ s : OrbitMatrix.Shift, Good 2391 s := by decide +kernel
private theorem row2392ok : ∀ s : OrbitMatrix.Shift, Good 2392 s := by decide +kernel
private theorem row2393ok : ∀ s : OrbitMatrix.Shift, Good 2393 s := by decide +kernel
private theorem row2394ok : ∀ s : OrbitMatrix.Shift, Good 2394 s := by decide +kernel
private theorem row2395ok : ∀ s : OrbitMatrix.Shift, Good 2395 s := by decide +kernel
private theorem row2396ok : ∀ s : OrbitMatrix.Shift, Good 2396 s := by decide +kernel
private theorem row2397ok : ∀ s : OrbitMatrix.Shift, Good 2397 s := by decide +kernel
private theorem row2398ok : ∀ s : OrbitMatrix.Shift, Good 2398 s := by decide +kernel
private theorem row2399ok : ∀ s : OrbitMatrix.Shift, Good 2399 s := by decide +kernel
theorem check2384 : ∀ i, 2384 ≤ i → i < 2400 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2384ok) (singleton row2385ok)) (joinRanges (singleton row2386ok) (singleton row2387ok))) (joinRanges (joinRanges (singleton row2388ok) (singleton row2389ok)) (joinRanges (singleton row2390ok) (singleton row2391ok)))) (joinRanges (joinRanges (joinRanges (singleton row2392ok) (singleton row2393ok)) (joinRanges (singleton row2394ok) (singleton row2395ok))) (joinRanges (joinRanges (singleton row2396ok) (singleton row2397ok)) (joinRanges (singleton row2398ok) (singleton row2399ok)))))
end Folkman.Solution.RoundTwo.Record
