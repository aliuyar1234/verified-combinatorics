import Folkman.Record.Checks.Check0816
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row912ok : ∀ s : OrbitMatrix.Shift, Good 912 s := by decide +kernel
private theorem row913ok : ∀ s : OrbitMatrix.Shift, Good 913 s := by decide +kernel
private theorem row914ok : ∀ s : OrbitMatrix.Shift, Good 914 s := by decide +kernel
private theorem row915ok : ∀ s : OrbitMatrix.Shift, Good 915 s := by decide +kernel
private theorem row916ok : ∀ s : OrbitMatrix.Shift, Good 916 s := by decide +kernel
private theorem row917ok : ∀ s : OrbitMatrix.Shift, Good 917 s := by decide +kernel
private theorem row918ok : ∀ s : OrbitMatrix.Shift, Good 918 s := by decide +kernel
private theorem row919ok : ∀ s : OrbitMatrix.Shift, Good 919 s := by decide +kernel
private theorem row920ok : ∀ s : OrbitMatrix.Shift, Good 920 s := by decide +kernel
private theorem row921ok : ∀ s : OrbitMatrix.Shift, Good 921 s := by decide +kernel
private theorem row922ok : ∀ s : OrbitMatrix.Shift, Good 922 s := by decide +kernel
private theorem row923ok : ∀ s : OrbitMatrix.Shift, Good 923 s := by decide +kernel
private theorem row924ok : ∀ s : OrbitMatrix.Shift, Good 924 s := by decide +kernel
private theorem row925ok : ∀ s : OrbitMatrix.Shift, Good 925 s := by decide +kernel
private theorem row926ok : ∀ s : OrbitMatrix.Shift, Good 926 s := by decide +kernel
private theorem row927ok : ∀ s : OrbitMatrix.Shift, Good 927 s := by decide +kernel
theorem check912 : ∀ i, 912 ≤ i → i < 928 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row912ok) (singleton row913ok)) (joinRanges (singleton row914ok) (singleton row915ok))) (joinRanges (joinRanges (singleton row916ok) (singleton row917ok)) (joinRanges (singleton row918ok) (singleton row919ok)))) (joinRanges (joinRanges (joinRanges (singleton row920ok) (singleton row921ok)) (joinRanges (singleton row922ok) (singleton row923ok))) (joinRanges (joinRanges (singleton row924ok) (singleton row925ok)) (joinRanges (singleton row926ok) (singleton row927ok)))))
end Folkman.Solution.RoundTwo.Record
