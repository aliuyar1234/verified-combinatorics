import Folkman.Record.Checks.Check0160
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row256ok : ∀ s : OrbitMatrix.Shift, Good 256 s := by decide +kernel
private theorem row257ok : ∀ s : OrbitMatrix.Shift, Good 257 s := by decide +kernel
private theorem row258ok : ∀ s : OrbitMatrix.Shift, Good 258 s := by decide +kernel
private theorem row259ok : ∀ s : OrbitMatrix.Shift, Good 259 s := by decide +kernel
private theorem row260ok : ∀ s : OrbitMatrix.Shift, Good 260 s := by decide +kernel
private theorem row261ok : ∀ s : OrbitMatrix.Shift, Good 261 s := by decide +kernel
private theorem row262ok : ∀ s : OrbitMatrix.Shift, Good 262 s := by decide +kernel
private theorem row263ok : ∀ s : OrbitMatrix.Shift, Good 263 s := by decide +kernel
private theorem row264ok : ∀ s : OrbitMatrix.Shift, Good 264 s := by decide +kernel
private theorem row265ok : ∀ s : OrbitMatrix.Shift, Good 265 s := by decide +kernel
private theorem row266ok : ∀ s : OrbitMatrix.Shift, Good 266 s := by decide +kernel
private theorem row267ok : ∀ s : OrbitMatrix.Shift, Good 267 s := by decide +kernel
private theorem row268ok : ∀ s : OrbitMatrix.Shift, Good 268 s := by decide +kernel
private theorem row269ok : ∀ s : OrbitMatrix.Shift, Good 269 s := by decide +kernel
private theorem row270ok : ∀ s : OrbitMatrix.Shift, Good 270 s := by decide +kernel
private theorem row271ok : ∀ s : OrbitMatrix.Shift, Good 271 s := by decide +kernel
theorem check256 : ∀ i, 256 ≤ i → i < 272 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row256ok) (singleton row257ok)) (joinRanges (singleton row258ok) (singleton row259ok))) (joinRanges (joinRanges (singleton row260ok) (singleton row261ok)) (joinRanges (singleton row262ok) (singleton row263ok)))) (joinRanges (joinRanges (joinRanges (singleton row264ok) (singleton row265ok)) (joinRanges (singleton row266ok) (singleton row267ok))) (joinRanges (joinRanges (singleton row268ok) (singleton row269ok)) (joinRanges (singleton row270ok) (singleton row271ok)))))
end Folkman.Solution.RoundTwo.Record
