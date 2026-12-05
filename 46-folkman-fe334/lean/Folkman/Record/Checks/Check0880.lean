import Folkman.Record.Checks.Check0784
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row880ok : ∀ s : OrbitMatrix.Shift, Good 880 s := by decide +kernel
private theorem row881ok : ∀ s : OrbitMatrix.Shift, Good 881 s := by decide +kernel
private theorem row882ok : ∀ s : OrbitMatrix.Shift, Good 882 s := by decide +kernel
private theorem row883ok : ∀ s : OrbitMatrix.Shift, Good 883 s := by decide +kernel
private theorem row884ok : ∀ s : OrbitMatrix.Shift, Good 884 s := by decide +kernel
private theorem row885ok : ∀ s : OrbitMatrix.Shift, Good 885 s := by decide +kernel
private theorem row886ok : ∀ s : OrbitMatrix.Shift, Good 886 s := by decide +kernel
private theorem row887ok : ∀ s : OrbitMatrix.Shift, Good 887 s := by decide +kernel
private theorem row888ok : ∀ s : OrbitMatrix.Shift, Good 888 s := by decide +kernel
private theorem row889ok : ∀ s : OrbitMatrix.Shift, Good 889 s := by decide +kernel
private theorem row890ok : ∀ s : OrbitMatrix.Shift, Good 890 s := by decide +kernel
private theorem row891ok : ∀ s : OrbitMatrix.Shift, Good 891 s := by decide +kernel
private theorem row892ok : ∀ s : OrbitMatrix.Shift, Good 892 s := by decide +kernel
private theorem row893ok : ∀ s : OrbitMatrix.Shift, Good 893 s := by decide +kernel
private theorem row894ok : ∀ s : OrbitMatrix.Shift, Good 894 s := by decide +kernel
private theorem row895ok : ∀ s : OrbitMatrix.Shift, Good 895 s := by decide +kernel
theorem check880 : ∀ i, 880 ≤ i → i < 896 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row880ok) (singleton row881ok)) (joinRanges (singleton row882ok) (singleton row883ok))) (joinRanges (joinRanges (singleton row884ok) (singleton row885ok)) (joinRanges (singleton row886ok) (singleton row887ok)))) (joinRanges (joinRanges (joinRanges (singleton row888ok) (singleton row889ok)) (joinRanges (singleton row890ok) (singleton row891ok))) (joinRanges (joinRanges (singleton row892ok) (singleton row893ok)) (joinRanges (singleton row894ok) (singleton row895ok)))))
end Folkman.Solution.RoundTwo.Record
