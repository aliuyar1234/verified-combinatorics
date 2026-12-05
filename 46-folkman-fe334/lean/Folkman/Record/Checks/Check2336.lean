import Folkman.Record.Checks.Check2240
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2336ok : ∀ s : OrbitMatrix.Shift, Good 2336 s := by decide +kernel
private theorem row2337ok : ∀ s : OrbitMatrix.Shift, Good 2337 s := by decide +kernel
private theorem row2338ok : ∀ s : OrbitMatrix.Shift, Good 2338 s := by decide +kernel
private theorem row2339ok : ∀ s : OrbitMatrix.Shift, Good 2339 s := by decide +kernel
private theorem row2340ok : ∀ s : OrbitMatrix.Shift, Good 2340 s := by decide +kernel
private theorem row2341ok : ∀ s : OrbitMatrix.Shift, Good 2341 s := by decide +kernel
private theorem row2342ok : ∀ s : OrbitMatrix.Shift, Good 2342 s := by decide +kernel
private theorem row2343ok : ∀ s : OrbitMatrix.Shift, Good 2343 s := by decide +kernel
private theorem row2344ok : ∀ s : OrbitMatrix.Shift, Good 2344 s := by decide +kernel
private theorem row2345ok : ∀ s : OrbitMatrix.Shift, Good 2345 s := by decide +kernel
private theorem row2346ok : ∀ s : OrbitMatrix.Shift, Good 2346 s := by decide +kernel
private theorem row2347ok : ∀ s : OrbitMatrix.Shift, Good 2347 s := by decide +kernel
private theorem row2348ok : ∀ s : OrbitMatrix.Shift, Good 2348 s := by decide +kernel
private theorem row2349ok : ∀ s : OrbitMatrix.Shift, Good 2349 s := by decide +kernel
private theorem row2350ok : ∀ s : OrbitMatrix.Shift, Good 2350 s := by decide +kernel
private theorem row2351ok : ∀ s : OrbitMatrix.Shift, Good 2351 s := by decide +kernel
theorem check2336 : ∀ i, 2336 ≤ i → i < 2352 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2336ok) (singleton row2337ok)) (joinRanges (singleton row2338ok) (singleton row2339ok))) (joinRanges (joinRanges (singleton row2340ok) (singleton row2341ok)) (joinRanges (singleton row2342ok) (singleton row2343ok)))) (joinRanges (joinRanges (joinRanges (singleton row2344ok) (singleton row2345ok)) (joinRanges (singleton row2346ok) (singleton row2347ok))) (joinRanges (joinRanges (singleton row2348ok) (singleton row2349ok)) (joinRanges (singleton row2350ok) (singleton row2351ok)))))
end Folkman.Solution.RoundTwo.Record
