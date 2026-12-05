import Folkman.Record.Checks.Check0016
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row112ok : ∀ s : OrbitMatrix.Shift, Good 112 s := by decide +kernel
private theorem row113ok : ∀ s : OrbitMatrix.Shift, Good 113 s := by decide +kernel
private theorem row114ok : ∀ s : OrbitMatrix.Shift, Good 114 s := by decide +kernel
private theorem row115ok : ∀ s : OrbitMatrix.Shift, Good 115 s := by decide +kernel
private theorem row116ok : ∀ s : OrbitMatrix.Shift, Good 116 s := by decide +kernel
private theorem row117ok : ∀ s : OrbitMatrix.Shift, Good 117 s := by decide +kernel
private theorem row118ok : ∀ s : OrbitMatrix.Shift, Good 118 s := by decide +kernel
private theorem row119ok : ∀ s : OrbitMatrix.Shift, Good 119 s := by decide +kernel
private theorem row120ok : ∀ s : OrbitMatrix.Shift, Good 120 s := by decide +kernel
private theorem row121ok : ∀ s : OrbitMatrix.Shift, Good 121 s := by decide +kernel
private theorem row122ok : ∀ s : OrbitMatrix.Shift, Good 122 s := by decide +kernel
private theorem row123ok : ∀ s : OrbitMatrix.Shift, Good 123 s := by decide +kernel
private theorem row124ok : ∀ s : OrbitMatrix.Shift, Good 124 s := by decide +kernel
private theorem row125ok : ∀ s : OrbitMatrix.Shift, Good 125 s := by decide +kernel
private theorem row126ok : ∀ s : OrbitMatrix.Shift, Good 126 s := by decide +kernel
private theorem row127ok : ∀ s : OrbitMatrix.Shift, Good 127 s := by decide +kernel
theorem check112 : ∀ i, 112 ≤ i → i < 128 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row112ok) (singleton row113ok)) (joinRanges (singleton row114ok) (singleton row115ok))) (joinRanges (joinRanges (singleton row116ok) (singleton row117ok)) (joinRanges (singleton row118ok) (singleton row119ok)))) (joinRanges (joinRanges (joinRanges (singleton row120ok) (singleton row121ok)) (joinRanges (singleton row122ok) (singleton row123ok))) (joinRanges (joinRanges (singleton row124ok) (singleton row125ok)) (joinRanges (singleton row126ok) (singleton row127ok)))))
end Folkman.Solution.RoundTwo.Record
