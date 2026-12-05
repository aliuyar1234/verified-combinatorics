import Folkman.Record.Checks.Check2256
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2352ok : ∀ s : OrbitMatrix.Shift, Good 2352 s := by decide +kernel
private theorem row2353ok : ∀ s : OrbitMatrix.Shift, Good 2353 s := by decide +kernel
private theorem row2354ok : ∀ s : OrbitMatrix.Shift, Good 2354 s := by decide +kernel
private theorem row2355ok : ∀ s : OrbitMatrix.Shift, Good 2355 s := by decide +kernel
private theorem row2356ok : ∀ s : OrbitMatrix.Shift, Good 2356 s := by decide +kernel
private theorem row2357ok : ∀ s : OrbitMatrix.Shift, Good 2357 s := by decide +kernel
private theorem row2358ok : ∀ s : OrbitMatrix.Shift, Good 2358 s := by decide +kernel
private theorem row2359ok : ∀ s : OrbitMatrix.Shift, Good 2359 s := by decide +kernel
private theorem row2360ok : ∀ s : OrbitMatrix.Shift, Good 2360 s := by decide +kernel
private theorem row2361ok : ∀ s : OrbitMatrix.Shift, Good 2361 s := by decide +kernel
private theorem row2362ok : ∀ s : OrbitMatrix.Shift, Good 2362 s := by decide +kernel
private theorem row2363ok : ∀ s : OrbitMatrix.Shift, Good 2363 s := by decide +kernel
private theorem row2364ok : ∀ s : OrbitMatrix.Shift, Good 2364 s := by decide +kernel
private theorem row2365ok : ∀ s : OrbitMatrix.Shift, Good 2365 s := by decide +kernel
private theorem row2366ok : ∀ s : OrbitMatrix.Shift, Good 2366 s := by decide +kernel
private theorem row2367ok : ∀ s : OrbitMatrix.Shift, Good 2367 s := by decide +kernel
theorem check2352 : ∀ i, 2352 ≤ i → i < 2368 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2352ok) (singleton row2353ok)) (joinRanges (singleton row2354ok) (singleton row2355ok))) (joinRanges (joinRanges (singleton row2356ok) (singleton row2357ok)) (joinRanges (singleton row2358ok) (singleton row2359ok)))) (joinRanges (joinRanges (joinRanges (singleton row2360ok) (singleton row2361ok)) (joinRanges (singleton row2362ok) (singleton row2363ok))) (joinRanges (joinRanges (singleton row2364ok) (singleton row2365ok)) (joinRanges (singleton row2366ok) (singleton row2367ok)))))
end Folkman.Solution.RoundTwo.Record
