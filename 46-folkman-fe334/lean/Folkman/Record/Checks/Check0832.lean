import Folkman.Record.Checks.Check0736
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row832ok : ∀ s : OrbitMatrix.Shift, Good 832 s := by decide +kernel
private theorem row833ok : ∀ s : OrbitMatrix.Shift, Good 833 s := by decide +kernel
private theorem row834ok : ∀ s : OrbitMatrix.Shift, Good 834 s := by decide +kernel
private theorem row835ok : ∀ s : OrbitMatrix.Shift, Good 835 s := by decide +kernel
private theorem row836ok : ∀ s : OrbitMatrix.Shift, Good 836 s := by decide +kernel
private theorem row837ok : ∀ s : OrbitMatrix.Shift, Good 837 s := by decide +kernel
private theorem row838ok : ∀ s : OrbitMatrix.Shift, Good 838 s := by decide +kernel
private theorem row839ok : ∀ s : OrbitMatrix.Shift, Good 839 s := by decide +kernel
private theorem row840ok : ∀ s : OrbitMatrix.Shift, Good 840 s := by decide +kernel
private theorem row841ok : ∀ s : OrbitMatrix.Shift, Good 841 s := by decide +kernel
private theorem row842ok : ∀ s : OrbitMatrix.Shift, Good 842 s := by decide +kernel
private theorem row843ok : ∀ s : OrbitMatrix.Shift, Good 843 s := by decide +kernel
private theorem row844ok : ∀ s : OrbitMatrix.Shift, Good 844 s := by decide +kernel
private theorem row845ok : ∀ s : OrbitMatrix.Shift, Good 845 s := by decide +kernel
private theorem row846ok : ∀ s : OrbitMatrix.Shift, Good 846 s := by decide +kernel
private theorem row847ok : ∀ s : OrbitMatrix.Shift, Good 847 s := by decide +kernel
theorem check832 : ∀ i, 832 ≤ i → i < 848 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row832ok) (singleton row833ok)) (joinRanges (singleton row834ok) (singleton row835ok))) (joinRanges (joinRanges (singleton row836ok) (singleton row837ok)) (joinRanges (singleton row838ok) (singleton row839ok)))) (joinRanges (joinRanges (joinRanges (singleton row840ok) (singleton row841ok)) (joinRanges (singleton row842ok) (singleton row843ok))) (joinRanges (joinRanges (singleton row844ok) (singleton row845ok)) (joinRanges (singleton row846ok) (singleton row847ok)))))
end Folkman.Solution.RoundTwo.Record
