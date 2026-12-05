import Folkman.Record.Checks.Check2656
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2752ok : ∀ s : OrbitMatrix.Shift, Good 2752 s := by decide +kernel
private theorem row2753ok : ∀ s : OrbitMatrix.Shift, Good 2753 s := by decide +kernel
private theorem row2754ok : ∀ s : OrbitMatrix.Shift, Good 2754 s := by decide +kernel
private theorem row2755ok : ∀ s : OrbitMatrix.Shift, Good 2755 s := by decide +kernel
private theorem row2756ok : ∀ s : OrbitMatrix.Shift, Good 2756 s := by decide +kernel
private theorem row2757ok : ∀ s : OrbitMatrix.Shift, Good 2757 s := by decide +kernel
private theorem row2758ok : ∀ s : OrbitMatrix.Shift, Good 2758 s := by decide +kernel
private theorem row2759ok : ∀ s : OrbitMatrix.Shift, Good 2759 s := by decide +kernel
private theorem row2760ok : ∀ s : OrbitMatrix.Shift, Good 2760 s := by decide +kernel
private theorem row2761ok : ∀ s : OrbitMatrix.Shift, Good 2761 s := by decide +kernel
private theorem row2762ok : ∀ s : OrbitMatrix.Shift, Good 2762 s := by decide +kernel
private theorem row2763ok : ∀ s : OrbitMatrix.Shift, Good 2763 s := by decide +kernel
private theorem row2764ok : ∀ s : OrbitMatrix.Shift, Good 2764 s := by decide +kernel
private theorem row2765ok : ∀ s : OrbitMatrix.Shift, Good 2765 s := by decide +kernel
private theorem row2766ok : ∀ s : OrbitMatrix.Shift, Good 2766 s := by decide +kernel
private theorem row2767ok : ∀ s : OrbitMatrix.Shift, Good 2767 s := by decide +kernel
theorem check2752 : ∀ i, 2752 ≤ i → i < 2768 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2752ok) (singleton row2753ok)) (joinRanges (singleton row2754ok) (singleton row2755ok))) (joinRanges (joinRanges (singleton row2756ok) (singleton row2757ok)) (joinRanges (singleton row2758ok) (singleton row2759ok)))) (joinRanges (joinRanges (joinRanges (singleton row2760ok) (singleton row2761ok)) (joinRanges (singleton row2762ok) (singleton row2763ok))) (joinRanges (joinRanges (singleton row2764ok) (singleton row2765ok)) (joinRanges (singleton row2766ok) (singleton row2767ok)))))
end Folkman.Solution.RoundTwo.Record
