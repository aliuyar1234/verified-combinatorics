import Folkman.Record.Checks.Check2816
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2912ok : ∀ s : OrbitMatrix.Shift, Good 2912 s := by decide +kernel
private theorem row2913ok : ∀ s : OrbitMatrix.Shift, Good 2913 s := by decide +kernel
private theorem row2914ok : ∀ s : OrbitMatrix.Shift, Good 2914 s := by decide +kernel
private theorem row2915ok : ∀ s : OrbitMatrix.Shift, Good 2915 s := by decide +kernel
private theorem row2916ok : ∀ s : OrbitMatrix.Shift, Good 2916 s := by decide +kernel
private theorem row2917ok : ∀ s : OrbitMatrix.Shift, Good 2917 s := by decide +kernel
private theorem row2918ok : ∀ s : OrbitMatrix.Shift, Good 2918 s := by decide +kernel
private theorem row2919ok : ∀ s : OrbitMatrix.Shift, Good 2919 s := by decide +kernel
private theorem row2920ok : ∀ s : OrbitMatrix.Shift, Good 2920 s := by decide +kernel
private theorem row2921ok : ∀ s : OrbitMatrix.Shift, Good 2921 s := by decide +kernel
private theorem row2922ok : ∀ s : OrbitMatrix.Shift, Good 2922 s := by decide +kernel
private theorem row2923ok : ∀ s : OrbitMatrix.Shift, Good 2923 s := by decide +kernel
private theorem row2924ok : ∀ s : OrbitMatrix.Shift, Good 2924 s := by decide +kernel
private theorem row2925ok : ∀ s : OrbitMatrix.Shift, Good 2925 s := by decide +kernel
private theorem row2926ok : ∀ s : OrbitMatrix.Shift, Good 2926 s := by decide +kernel
private theorem row2927ok : ∀ s : OrbitMatrix.Shift, Good 2927 s := by decide +kernel
theorem check2912 : ∀ i, 2912 ≤ i → i < 2928 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2912ok) (singleton row2913ok)) (joinRanges (singleton row2914ok) (singleton row2915ok))) (joinRanges (joinRanges (singleton row2916ok) (singleton row2917ok)) (joinRanges (singleton row2918ok) (singleton row2919ok)))) (joinRanges (joinRanges (joinRanges (singleton row2920ok) (singleton row2921ok)) (joinRanges (singleton row2922ok) (singleton row2923ok))) (joinRanges (joinRanges (singleton row2924ok) (singleton row2925ok)) (joinRanges (singleton row2926ok) (singleton row2927ok)))))
end Folkman.Solution.RoundTwo.Record
