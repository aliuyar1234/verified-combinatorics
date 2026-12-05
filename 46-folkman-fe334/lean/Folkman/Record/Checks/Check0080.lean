import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row80ok : ∀ s : OrbitMatrix.Shift, Good 80 s := by decide +kernel
private theorem row81ok : ∀ s : OrbitMatrix.Shift, Good 81 s := by decide +kernel
private theorem row82ok : ∀ s : OrbitMatrix.Shift, Good 82 s := by decide +kernel
private theorem row83ok : ∀ s : OrbitMatrix.Shift, Good 83 s := by decide +kernel
private theorem row84ok : ∀ s : OrbitMatrix.Shift, Good 84 s := by decide +kernel
private theorem row85ok : ∀ s : OrbitMatrix.Shift, Good 85 s := by decide +kernel
private theorem row86ok : ∀ s : OrbitMatrix.Shift, Good 86 s := by decide +kernel
private theorem row87ok : ∀ s : OrbitMatrix.Shift, Good 87 s := by decide +kernel
private theorem row88ok : ∀ s : OrbitMatrix.Shift, Good 88 s := by decide +kernel
private theorem row89ok : ∀ s : OrbitMatrix.Shift, Good 89 s := by decide +kernel
private theorem row90ok : ∀ s : OrbitMatrix.Shift, Good 90 s := by decide +kernel
private theorem row91ok : ∀ s : OrbitMatrix.Shift, Good 91 s := by decide +kernel
private theorem row92ok : ∀ s : OrbitMatrix.Shift, Good 92 s := by decide +kernel
private theorem row93ok : ∀ s : OrbitMatrix.Shift, Good 93 s := by decide +kernel
private theorem row94ok : ∀ s : OrbitMatrix.Shift, Good 94 s := by decide +kernel
private theorem row95ok : ∀ s : OrbitMatrix.Shift, Good 95 s := by decide +kernel
theorem check80 : ∀ i, 80 ≤ i → i < 96 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row80ok) (singleton row81ok)) (joinRanges (singleton row82ok) (singleton row83ok))) (joinRanges (joinRanges (singleton row84ok) (singleton row85ok)) (joinRanges (singleton row86ok) (singleton row87ok)))) (joinRanges (joinRanges (joinRanges (singleton row88ok) (singleton row89ok)) (joinRanges (singleton row90ok) (singleton row91ok))) (joinRanges (joinRanges (singleton row92ok) (singleton row93ok)) (joinRanges (singleton row94ok) (singleton row95ok)))))
end Folkman.Solution.RoundTwo.Record
