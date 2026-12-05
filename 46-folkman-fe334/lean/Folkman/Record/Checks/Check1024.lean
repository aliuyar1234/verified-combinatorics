import Folkman.Record.Checks.Check0928
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1024ok : ∀ s : OrbitMatrix.Shift, Good 1024 s := by decide +kernel
private theorem row1025ok : ∀ s : OrbitMatrix.Shift, Good 1025 s := by decide +kernel
private theorem row1026ok : ∀ s : OrbitMatrix.Shift, Good 1026 s := by decide +kernel
private theorem row1027ok : ∀ s : OrbitMatrix.Shift, Good 1027 s := by decide +kernel
private theorem row1028ok : ∀ s : OrbitMatrix.Shift, Good 1028 s := by decide +kernel
private theorem row1029ok : ∀ s : OrbitMatrix.Shift, Good 1029 s := by decide +kernel
private theorem row1030ok : ∀ s : OrbitMatrix.Shift, Good 1030 s := by decide +kernel
private theorem row1031ok : ∀ s : OrbitMatrix.Shift, Good 1031 s := by decide +kernel
private theorem row1032ok : ∀ s : OrbitMatrix.Shift, Good 1032 s := by decide +kernel
private theorem row1033ok : ∀ s : OrbitMatrix.Shift, Good 1033 s := by decide +kernel
private theorem row1034ok : ∀ s : OrbitMatrix.Shift, Good 1034 s := by decide +kernel
private theorem row1035ok : ∀ s : OrbitMatrix.Shift, Good 1035 s := by decide +kernel
private theorem row1036ok : ∀ s : OrbitMatrix.Shift, Good 1036 s := by decide +kernel
private theorem row1037ok : ∀ s : OrbitMatrix.Shift, Good 1037 s := by decide +kernel
private theorem row1038ok : ∀ s : OrbitMatrix.Shift, Good 1038 s := by decide +kernel
private theorem row1039ok : ∀ s : OrbitMatrix.Shift, Good 1039 s := by decide +kernel
theorem check1024 : ∀ i, 1024 ≤ i → i < 1040 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1024ok) (singleton row1025ok)) (joinRanges (singleton row1026ok) (singleton row1027ok))) (joinRanges (joinRanges (singleton row1028ok) (singleton row1029ok)) (joinRanges (singleton row1030ok) (singleton row1031ok)))) (joinRanges (joinRanges (joinRanges (singleton row1032ok) (singleton row1033ok)) (joinRanges (singleton row1034ok) (singleton row1035ok))) (joinRanges (joinRanges (singleton row1036ok) (singleton row1037ok)) (joinRanges (singleton row1038ok) (singleton row1039ok)))))
end Folkman.Solution.RoundTwo.Record
