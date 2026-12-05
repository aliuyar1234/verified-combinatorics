import Folkman.Record.Checks.Check0704
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row800ok : ∀ s : OrbitMatrix.Shift, Good 800 s := by decide +kernel
private theorem row801ok : ∀ s : OrbitMatrix.Shift, Good 801 s := by decide +kernel
private theorem row802ok : ∀ s : OrbitMatrix.Shift, Good 802 s := by decide +kernel
private theorem row803ok : ∀ s : OrbitMatrix.Shift, Good 803 s := by decide +kernel
private theorem row804ok : ∀ s : OrbitMatrix.Shift, Good 804 s := by decide +kernel
private theorem row805ok : ∀ s : OrbitMatrix.Shift, Good 805 s := by decide +kernel
private theorem row806ok : ∀ s : OrbitMatrix.Shift, Good 806 s := by decide +kernel
private theorem row807ok : ∀ s : OrbitMatrix.Shift, Good 807 s := by decide +kernel
private theorem row808ok : ∀ s : OrbitMatrix.Shift, Good 808 s := by decide +kernel
private theorem row809ok : ∀ s : OrbitMatrix.Shift, Good 809 s := by decide +kernel
private theorem row810ok : ∀ s : OrbitMatrix.Shift, Good 810 s := by decide +kernel
private theorem row811ok : ∀ s : OrbitMatrix.Shift, Good 811 s := by decide +kernel
private theorem row812ok : ∀ s : OrbitMatrix.Shift, Good 812 s := by decide +kernel
private theorem row813ok : ∀ s : OrbitMatrix.Shift, Good 813 s := by decide +kernel
private theorem row814ok : ∀ s : OrbitMatrix.Shift, Good 814 s := by decide +kernel
private theorem row815ok : ∀ s : OrbitMatrix.Shift, Good 815 s := by decide +kernel
theorem check800 : ∀ i, 800 ≤ i → i < 816 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row800ok) (singleton row801ok)) (joinRanges (singleton row802ok) (singleton row803ok))) (joinRanges (joinRanges (singleton row804ok) (singleton row805ok)) (joinRanges (singleton row806ok) (singleton row807ok)))) (joinRanges (joinRanges (joinRanges (singleton row808ok) (singleton row809ok)) (joinRanges (singleton row810ok) (singleton row811ok))) (joinRanges (joinRanges (singleton row812ok) (singleton row813ok)) (joinRanges (singleton row814ok) (singleton row815ok)))))
end Folkman.Solution.RoundTwo.Record
