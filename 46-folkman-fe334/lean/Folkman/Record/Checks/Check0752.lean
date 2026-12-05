import Folkman.Record.Checks.Check0656
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row752ok : ∀ s : OrbitMatrix.Shift, Good 752 s := by decide +kernel
private theorem row753ok : ∀ s : OrbitMatrix.Shift, Good 753 s := by decide +kernel
private theorem row754ok : ∀ s : OrbitMatrix.Shift, Good 754 s := by decide +kernel
private theorem row755ok : ∀ s : OrbitMatrix.Shift, Good 755 s := by decide +kernel
private theorem row756ok : ∀ s : OrbitMatrix.Shift, Good 756 s := by decide +kernel
private theorem row757ok : ∀ s : OrbitMatrix.Shift, Good 757 s := by decide +kernel
private theorem row758ok : ∀ s : OrbitMatrix.Shift, Good 758 s := by decide +kernel
private theorem row759ok : ∀ s : OrbitMatrix.Shift, Good 759 s := by decide +kernel
private theorem row760ok : ∀ s : OrbitMatrix.Shift, Good 760 s := by decide +kernel
private theorem row761ok : ∀ s : OrbitMatrix.Shift, Good 761 s := by decide +kernel
private theorem row762ok : ∀ s : OrbitMatrix.Shift, Good 762 s := by decide +kernel
private theorem row763ok : ∀ s : OrbitMatrix.Shift, Good 763 s := by decide +kernel
private theorem row764ok : ∀ s : OrbitMatrix.Shift, Good 764 s := by decide +kernel
private theorem row765ok : ∀ s : OrbitMatrix.Shift, Good 765 s := by decide +kernel
private theorem row766ok : ∀ s : OrbitMatrix.Shift, Good 766 s := by decide +kernel
private theorem row767ok : ∀ s : OrbitMatrix.Shift, Good 767 s := by decide +kernel
theorem check752 : ∀ i, 752 ≤ i → i < 768 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row752ok) (singleton row753ok)) (joinRanges (singleton row754ok) (singleton row755ok))) (joinRanges (joinRanges (singleton row756ok) (singleton row757ok)) (joinRanges (singleton row758ok) (singleton row759ok)))) (joinRanges (joinRanges (joinRanges (singleton row760ok) (singleton row761ok)) (joinRanges (singleton row762ok) (singleton row763ok))) (joinRanges (joinRanges (singleton row764ok) (singleton row765ok)) (joinRanges (singleton row766ok) (singleton row767ok)))))
end Folkman.Solution.RoundTwo.Record
