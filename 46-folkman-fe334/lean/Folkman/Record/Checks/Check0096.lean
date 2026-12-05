import Folkman.Record.Checks.Check0000
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row96ok : ∀ s : OrbitMatrix.Shift, Good 96 s := by decide +kernel
private theorem row97ok : ∀ s : OrbitMatrix.Shift, Good 97 s := by decide +kernel
private theorem row98ok : ∀ s : OrbitMatrix.Shift, Good 98 s := by decide +kernel
private theorem row99ok : ∀ s : OrbitMatrix.Shift, Good 99 s := by decide +kernel
private theorem row100ok : ∀ s : OrbitMatrix.Shift, Good 100 s := by decide +kernel
private theorem row101ok : ∀ s : OrbitMatrix.Shift, Good 101 s := by decide +kernel
private theorem row102ok : ∀ s : OrbitMatrix.Shift, Good 102 s := by decide +kernel
private theorem row103ok : ∀ s : OrbitMatrix.Shift, Good 103 s := by decide +kernel
private theorem row104ok : ∀ s : OrbitMatrix.Shift, Good 104 s := by decide +kernel
private theorem row105ok : ∀ s : OrbitMatrix.Shift, Good 105 s := by decide +kernel
private theorem row106ok : ∀ s : OrbitMatrix.Shift, Good 106 s := by decide +kernel
private theorem row107ok : ∀ s : OrbitMatrix.Shift, Good 107 s := by decide +kernel
private theorem row108ok : ∀ s : OrbitMatrix.Shift, Good 108 s := by decide +kernel
private theorem row109ok : ∀ s : OrbitMatrix.Shift, Good 109 s := by decide +kernel
private theorem row110ok : ∀ s : OrbitMatrix.Shift, Good 110 s := by decide +kernel
private theorem row111ok : ∀ s : OrbitMatrix.Shift, Good 111 s := by decide +kernel
theorem check96 : ∀ i, 96 ≤ i → i < 112 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row96ok) (singleton row97ok)) (joinRanges (singleton row98ok) (singleton row99ok))) (joinRanges (joinRanges (singleton row100ok) (singleton row101ok)) (joinRanges (singleton row102ok) (singleton row103ok)))) (joinRanges (joinRanges (joinRanges (singleton row104ok) (singleton row105ok)) (joinRanges (singleton row106ok) (singleton row107ok))) (joinRanges (joinRanges (singleton row108ok) (singleton row109ok)) (joinRanges (singleton row110ok) (singleton row111ok)))))
end Folkman.Solution.RoundTwo.Record
