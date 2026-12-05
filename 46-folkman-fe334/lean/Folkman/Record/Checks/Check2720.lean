import Folkman.Record.Checks.Check2624
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2720ok : ∀ s : OrbitMatrix.Shift, Good 2720 s := by decide +kernel
private theorem row2721ok : ∀ s : OrbitMatrix.Shift, Good 2721 s := by decide +kernel
private theorem row2722ok : ∀ s : OrbitMatrix.Shift, Good 2722 s := by decide +kernel
private theorem row2723ok : ∀ s : OrbitMatrix.Shift, Good 2723 s := by decide +kernel
private theorem row2724ok : ∀ s : OrbitMatrix.Shift, Good 2724 s := by decide +kernel
private theorem row2725ok : ∀ s : OrbitMatrix.Shift, Good 2725 s := by decide +kernel
private theorem row2726ok : ∀ s : OrbitMatrix.Shift, Good 2726 s := by decide +kernel
private theorem row2727ok : ∀ s : OrbitMatrix.Shift, Good 2727 s := by decide +kernel
private theorem row2728ok : ∀ s : OrbitMatrix.Shift, Good 2728 s := by decide +kernel
private theorem row2729ok : ∀ s : OrbitMatrix.Shift, Good 2729 s := by decide +kernel
private theorem row2730ok : ∀ s : OrbitMatrix.Shift, Good 2730 s := by decide +kernel
private theorem row2731ok : ∀ s : OrbitMatrix.Shift, Good 2731 s := by decide +kernel
private theorem row2732ok : ∀ s : OrbitMatrix.Shift, Good 2732 s := by decide +kernel
private theorem row2733ok : ∀ s : OrbitMatrix.Shift, Good 2733 s := by decide +kernel
private theorem row2734ok : ∀ s : OrbitMatrix.Shift, Good 2734 s := by decide +kernel
private theorem row2735ok : ∀ s : OrbitMatrix.Shift, Good 2735 s := by decide +kernel
theorem check2720 : ∀ i, 2720 ≤ i → i < 2736 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2720ok) (singleton row2721ok)) (joinRanges (singleton row2722ok) (singleton row2723ok))) (joinRanges (joinRanges (singleton row2724ok) (singleton row2725ok)) (joinRanges (singleton row2726ok) (singleton row2727ok)))) (joinRanges (joinRanges (joinRanges (singleton row2728ok) (singleton row2729ok)) (joinRanges (singleton row2730ok) (singleton row2731ok))) (joinRanges (joinRanges (singleton row2732ok) (singleton row2733ok)) (joinRanges (singleton row2734ok) (singleton row2735ok)))))
end Folkman.Solution.RoundTwo.Record
