import Folkman.Record.Checks.Check0864
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row960ok : ∀ s : OrbitMatrix.Shift, Good 960 s := by decide +kernel
private theorem row961ok : ∀ s : OrbitMatrix.Shift, Good 961 s := by decide +kernel
private theorem row962ok : ∀ s : OrbitMatrix.Shift, Good 962 s := by decide +kernel
private theorem row963ok : ∀ s : OrbitMatrix.Shift, Good 963 s := by decide +kernel
private theorem row964ok : ∀ s : OrbitMatrix.Shift, Good 964 s := by decide +kernel
private theorem row965ok : ∀ s : OrbitMatrix.Shift, Good 965 s := by decide +kernel
private theorem row966ok : ∀ s : OrbitMatrix.Shift, Good 966 s := by decide +kernel
private theorem row967ok : ∀ s : OrbitMatrix.Shift, Good 967 s := by decide +kernel
private theorem row968ok : ∀ s : OrbitMatrix.Shift, Good 968 s := by decide +kernel
private theorem row969ok : ∀ s : OrbitMatrix.Shift, Good 969 s := by decide +kernel
private theorem row970ok : ∀ s : OrbitMatrix.Shift, Good 970 s := by decide +kernel
private theorem row971ok : ∀ s : OrbitMatrix.Shift, Good 971 s := by decide +kernel
private theorem row972ok : ∀ s : OrbitMatrix.Shift, Good 972 s := by decide +kernel
private theorem row973ok : ∀ s : OrbitMatrix.Shift, Good 973 s := by decide +kernel
private theorem row974ok : ∀ s : OrbitMatrix.Shift, Good 974 s := by decide +kernel
private theorem row975ok : ∀ s : OrbitMatrix.Shift, Good 975 s := by decide +kernel
theorem check960 : ∀ i, 960 ≤ i → i < 976 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row960ok) (singleton row961ok)) (joinRanges (singleton row962ok) (singleton row963ok))) (joinRanges (joinRanges (singleton row964ok) (singleton row965ok)) (joinRanges (singleton row966ok) (singleton row967ok)))) (joinRanges (joinRanges (joinRanges (singleton row968ok) (singleton row969ok)) (joinRanges (singleton row970ok) (singleton row971ok))) (joinRanges (joinRanges (singleton row972ok) (singleton row973ok)) (joinRanges (singleton row974ok) (singleton row975ok)))))
end Folkman.Solution.RoundTwo.Record
