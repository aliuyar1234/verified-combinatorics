import Folkman.Record.Checks.Check0240
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row336ok : ∀ s : OrbitMatrix.Shift, Good 336 s := by decide +kernel
private theorem row337ok : ∀ s : OrbitMatrix.Shift, Good 337 s := by decide +kernel
private theorem row338ok : ∀ s : OrbitMatrix.Shift, Good 338 s := by decide +kernel
private theorem row339ok : ∀ s : OrbitMatrix.Shift, Good 339 s := by decide +kernel
private theorem row340ok : ∀ s : OrbitMatrix.Shift, Good 340 s := by decide +kernel
private theorem row341ok : ∀ s : OrbitMatrix.Shift, Good 341 s := by decide +kernel
private theorem row342ok : ∀ s : OrbitMatrix.Shift, Good 342 s := by decide +kernel
private theorem row343ok : ∀ s : OrbitMatrix.Shift, Good 343 s := by decide +kernel
private theorem row344ok : ∀ s : OrbitMatrix.Shift, Good 344 s := by decide +kernel
private theorem row345ok : ∀ s : OrbitMatrix.Shift, Good 345 s := by decide +kernel
private theorem row346ok : ∀ s : OrbitMatrix.Shift, Good 346 s := by decide +kernel
private theorem row347ok : ∀ s : OrbitMatrix.Shift, Good 347 s := by decide +kernel
private theorem row348ok : ∀ s : OrbitMatrix.Shift, Good 348 s := by decide +kernel
private theorem row349ok : ∀ s : OrbitMatrix.Shift, Good 349 s := by decide +kernel
private theorem row350ok : ∀ s : OrbitMatrix.Shift, Good 350 s := by decide +kernel
private theorem row351ok : ∀ s : OrbitMatrix.Shift, Good 351 s := by decide +kernel
theorem check336 : ∀ i, 336 ≤ i → i < 352 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row336ok) (singleton row337ok)) (joinRanges (singleton row338ok) (singleton row339ok))) (joinRanges (joinRanges (singleton row340ok) (singleton row341ok)) (joinRanges (singleton row342ok) (singleton row343ok)))) (joinRanges (joinRanges (joinRanges (singleton row344ok) (singleton row345ok)) (joinRanges (singleton row346ok) (singleton row347ok))) (joinRanges (joinRanges (singleton row348ok) (singleton row349ok)) (joinRanges (singleton row350ok) (singleton row351ok)))))
end Folkman.Solution.RoundTwo.Record
