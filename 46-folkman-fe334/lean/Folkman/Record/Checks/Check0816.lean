import Folkman.Record.Checks.Check0720
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row816ok : ∀ s : OrbitMatrix.Shift, Good 816 s := by decide +kernel
private theorem row817ok : ∀ s : OrbitMatrix.Shift, Good 817 s := by decide +kernel
private theorem row818ok : ∀ s : OrbitMatrix.Shift, Good 818 s := by decide +kernel
private theorem row819ok : ∀ s : OrbitMatrix.Shift, Good 819 s := by decide +kernel
private theorem row820ok : ∀ s : OrbitMatrix.Shift, Good 820 s := by decide +kernel
private theorem row821ok : ∀ s : OrbitMatrix.Shift, Good 821 s := by decide +kernel
private theorem row822ok : ∀ s : OrbitMatrix.Shift, Good 822 s := by decide +kernel
private theorem row823ok : ∀ s : OrbitMatrix.Shift, Good 823 s := by decide +kernel
private theorem row824ok : ∀ s : OrbitMatrix.Shift, Good 824 s := by decide +kernel
private theorem row825ok : ∀ s : OrbitMatrix.Shift, Good 825 s := by decide +kernel
private theorem row826ok : ∀ s : OrbitMatrix.Shift, Good 826 s := by decide +kernel
private theorem row827ok : ∀ s : OrbitMatrix.Shift, Good 827 s := by decide +kernel
private theorem row828ok : ∀ s : OrbitMatrix.Shift, Good 828 s := by decide +kernel
private theorem row829ok : ∀ s : OrbitMatrix.Shift, Good 829 s := by decide +kernel
private theorem row830ok : ∀ s : OrbitMatrix.Shift, Good 830 s := by decide +kernel
private theorem row831ok : ∀ s : OrbitMatrix.Shift, Good 831 s := by decide +kernel
theorem check816 : ∀ i, 816 ≤ i → i < 832 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row816ok) (singleton row817ok)) (joinRanges (singleton row818ok) (singleton row819ok))) (joinRanges (joinRanges (singleton row820ok) (singleton row821ok)) (joinRanges (singleton row822ok) (singleton row823ok)))) (joinRanges (joinRanges (joinRanges (singleton row824ok) (singleton row825ok)) (joinRanges (singleton row826ok) (singleton row827ok))) (joinRanges (joinRanges (singleton row828ok) (singleton row829ok)) (joinRanges (singleton row830ok) (singleton row831ok)))))
end Folkman.Solution.RoundTwo.Record
