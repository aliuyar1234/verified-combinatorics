import Folkman.Record.Checks.Check0624
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row720ok : ∀ s : OrbitMatrix.Shift, Good 720 s := by decide +kernel
private theorem row721ok : ∀ s : OrbitMatrix.Shift, Good 721 s := by decide +kernel
private theorem row722ok : ∀ s : OrbitMatrix.Shift, Good 722 s := by decide +kernel
private theorem row723ok : ∀ s : OrbitMatrix.Shift, Good 723 s := by decide +kernel
private theorem row724ok : ∀ s : OrbitMatrix.Shift, Good 724 s := by decide +kernel
private theorem row725ok : ∀ s : OrbitMatrix.Shift, Good 725 s := by decide +kernel
private theorem row726ok : ∀ s : OrbitMatrix.Shift, Good 726 s := by decide +kernel
private theorem row727ok : ∀ s : OrbitMatrix.Shift, Good 727 s := by decide +kernel
private theorem row728ok : ∀ s : OrbitMatrix.Shift, Good 728 s := by decide +kernel
private theorem row729ok : ∀ s : OrbitMatrix.Shift, Good 729 s := by decide +kernel
private theorem row730ok : ∀ s : OrbitMatrix.Shift, Good 730 s := by decide +kernel
private theorem row731ok : ∀ s : OrbitMatrix.Shift, Good 731 s := by decide +kernel
private theorem row732ok : ∀ s : OrbitMatrix.Shift, Good 732 s := by decide +kernel
private theorem row733ok : ∀ s : OrbitMatrix.Shift, Good 733 s := by decide +kernel
private theorem row734ok : ∀ s : OrbitMatrix.Shift, Good 734 s := by decide +kernel
private theorem row735ok : ∀ s : OrbitMatrix.Shift, Good 735 s := by decide +kernel
theorem check720 : ∀ i, 720 ≤ i → i < 736 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row720ok) (singleton row721ok)) (joinRanges (singleton row722ok) (singleton row723ok))) (joinRanges (joinRanges (singleton row724ok) (singleton row725ok)) (joinRanges (singleton row726ok) (singleton row727ok)))) (joinRanges (joinRanges (joinRanges (singleton row728ok) (singleton row729ok)) (joinRanges (singleton row730ok) (singleton row731ok))) (joinRanges (joinRanges (singleton row732ok) (singleton row733ok)) (joinRanges (singleton row734ok) (singleton row735ok)))))
end Folkman.Solution.RoundTwo.Record
