import Folkman.Record.Checks.Check2272
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2368ok : ∀ s : OrbitMatrix.Shift, Good 2368 s := by decide +kernel
private theorem row2369ok : ∀ s : OrbitMatrix.Shift, Good 2369 s := by decide +kernel
private theorem row2370ok : ∀ s : OrbitMatrix.Shift, Good 2370 s := by decide +kernel
private theorem row2371ok : ∀ s : OrbitMatrix.Shift, Good 2371 s := by decide +kernel
private theorem row2372ok : ∀ s : OrbitMatrix.Shift, Good 2372 s := by decide +kernel
private theorem row2373ok : ∀ s : OrbitMatrix.Shift, Good 2373 s := by decide +kernel
private theorem row2374ok : ∀ s : OrbitMatrix.Shift, Good 2374 s := by decide +kernel
private theorem row2375ok : ∀ s : OrbitMatrix.Shift, Good 2375 s := by decide +kernel
private theorem row2376ok : ∀ s : OrbitMatrix.Shift, Good 2376 s := by decide +kernel
private theorem row2377ok : ∀ s : OrbitMatrix.Shift, Good 2377 s := by decide +kernel
private theorem row2378ok : ∀ s : OrbitMatrix.Shift, Good 2378 s := by decide +kernel
private theorem row2379ok : ∀ s : OrbitMatrix.Shift, Good 2379 s := by decide +kernel
private theorem row2380ok : ∀ s : OrbitMatrix.Shift, Good 2380 s := by decide +kernel
private theorem row2381ok : ∀ s : OrbitMatrix.Shift, Good 2381 s := by decide +kernel
private theorem row2382ok : ∀ s : OrbitMatrix.Shift, Good 2382 s := by decide +kernel
private theorem row2383ok : ∀ s : OrbitMatrix.Shift, Good 2383 s := by decide +kernel
theorem check2368 : ∀ i, 2368 ≤ i → i < 2384 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2368ok) (singleton row2369ok)) (joinRanges (singleton row2370ok) (singleton row2371ok))) (joinRanges (joinRanges (singleton row2372ok) (singleton row2373ok)) (joinRanges (singleton row2374ok) (singleton row2375ok)))) (joinRanges (joinRanges (joinRanges (singleton row2376ok) (singleton row2377ok)) (joinRanges (singleton row2378ok) (singleton row2379ok))) (joinRanges (joinRanges (singleton row2380ok) (singleton row2381ok)) (joinRanges (singleton row2382ok) (singleton row2383ok)))))
end Folkman.Solution.RoundTwo.Record
