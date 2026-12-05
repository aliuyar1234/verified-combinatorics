import Folkman.Record.Checks.Check0032
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row128ok : ∀ s : OrbitMatrix.Shift, Good 128 s := by decide +kernel
private theorem row129ok : ∀ s : OrbitMatrix.Shift, Good 129 s := by decide +kernel
private theorem row130ok : ∀ s : OrbitMatrix.Shift, Good 130 s := by decide +kernel
private theorem row131ok : ∀ s : OrbitMatrix.Shift, Good 131 s := by decide +kernel
private theorem row132ok : ∀ s : OrbitMatrix.Shift, Good 132 s := by decide +kernel
private theorem row133ok : ∀ s : OrbitMatrix.Shift, Good 133 s := by decide +kernel
private theorem row134ok : ∀ s : OrbitMatrix.Shift, Good 134 s := by decide +kernel
private theorem row135ok : ∀ s : OrbitMatrix.Shift, Good 135 s := by decide +kernel
private theorem row136ok : ∀ s : OrbitMatrix.Shift, Good 136 s := by decide +kernel
private theorem row137ok : ∀ s : OrbitMatrix.Shift, Good 137 s := by decide +kernel
private theorem row138ok : ∀ s : OrbitMatrix.Shift, Good 138 s := by decide +kernel
private theorem row139ok : ∀ s : OrbitMatrix.Shift, Good 139 s := by decide +kernel
private theorem row140ok : ∀ s : OrbitMatrix.Shift, Good 140 s := by decide +kernel
private theorem row141ok : ∀ s : OrbitMatrix.Shift, Good 141 s := by decide +kernel
private theorem row142ok : ∀ s : OrbitMatrix.Shift, Good 142 s := by decide +kernel
private theorem row143ok : ∀ s : OrbitMatrix.Shift, Good 143 s := by decide +kernel
theorem check128 : ∀ i, 128 ≤ i → i < 144 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row128ok) (singleton row129ok)) (joinRanges (singleton row130ok) (singleton row131ok))) (joinRanges (joinRanges (singleton row132ok) (singleton row133ok)) (joinRanges (singleton row134ok) (singleton row135ok)))) (joinRanges (joinRanges (joinRanges (singleton row136ok) (singleton row137ok)) (joinRanges (singleton row138ok) (singleton row139ok))) (joinRanges (joinRanges (singleton row140ok) (singleton row141ok)) (joinRanges (singleton row142ok) (singleton row143ok)))))
end Folkman.Solution.RoundTwo.Record
