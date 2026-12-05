import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row64ok : ∀ s : OrbitMatrix.Shift, Good 64 s := by decide +kernel
private theorem row65ok : ∀ s : OrbitMatrix.Shift, Good 65 s := by decide +kernel
private theorem row66ok : ∀ s : OrbitMatrix.Shift, Good 66 s := by decide +kernel
private theorem row67ok : ∀ s : OrbitMatrix.Shift, Good 67 s := by decide +kernel
private theorem row68ok : ∀ s : OrbitMatrix.Shift, Good 68 s := by decide +kernel
private theorem row69ok : ∀ s : OrbitMatrix.Shift, Good 69 s := by decide +kernel
private theorem row70ok : ∀ s : OrbitMatrix.Shift, Good 70 s := by decide +kernel
private theorem row71ok : ∀ s : OrbitMatrix.Shift, Good 71 s := by decide +kernel
private theorem row72ok : ∀ s : OrbitMatrix.Shift, Good 72 s := by decide +kernel
private theorem row73ok : ∀ s : OrbitMatrix.Shift, Good 73 s := by decide +kernel
private theorem row74ok : ∀ s : OrbitMatrix.Shift, Good 74 s := by decide +kernel
private theorem row75ok : ∀ s : OrbitMatrix.Shift, Good 75 s := by decide +kernel
private theorem row76ok : ∀ s : OrbitMatrix.Shift, Good 76 s := by decide +kernel
private theorem row77ok : ∀ s : OrbitMatrix.Shift, Good 77 s := by decide +kernel
private theorem row78ok : ∀ s : OrbitMatrix.Shift, Good 78 s := by decide +kernel
private theorem row79ok : ∀ s : OrbitMatrix.Shift, Good 79 s := by decide +kernel
theorem check64 : ∀ i, 64 ≤ i → i < 80 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row64ok) (singleton row65ok)) (joinRanges (singleton row66ok) (singleton row67ok))) (joinRanges (joinRanges (singleton row68ok) (singleton row69ok)) (joinRanges (singleton row70ok) (singleton row71ok)))) (joinRanges (joinRanges (joinRanges (singleton row72ok) (singleton row73ok)) (joinRanges (singleton row74ok) (singleton row75ok))) (joinRanges (joinRanges (singleton row76ok) (singleton row77ok)) (joinRanges (singleton row78ok) (singleton row79ok)))))
end Folkman.Solution.RoundTwo.Record
