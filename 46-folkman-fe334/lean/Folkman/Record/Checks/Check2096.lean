import Folkman.Record.Checks.Check2000
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2096ok : ∀ s : OrbitMatrix.Shift, Good 2096 s := by decide +kernel
private theorem row2097ok : ∀ s : OrbitMatrix.Shift, Good 2097 s := by decide +kernel
private theorem row2098ok : ∀ s : OrbitMatrix.Shift, Good 2098 s := by decide +kernel
private theorem row2099ok : ∀ s : OrbitMatrix.Shift, Good 2099 s := by decide +kernel
private theorem row2100ok : ∀ s : OrbitMatrix.Shift, Good 2100 s := by decide +kernel
private theorem row2101ok : ∀ s : OrbitMatrix.Shift, Good 2101 s := by decide +kernel
private theorem row2102ok : ∀ s : OrbitMatrix.Shift, Good 2102 s := by decide +kernel
private theorem row2103ok : ∀ s : OrbitMatrix.Shift, Good 2103 s := by decide +kernel
private theorem row2104ok : ∀ s : OrbitMatrix.Shift, Good 2104 s := by decide +kernel
private theorem row2105ok : ∀ s : OrbitMatrix.Shift, Good 2105 s := by decide +kernel
private theorem row2106ok : ∀ s : OrbitMatrix.Shift, Good 2106 s := by decide +kernel
private theorem row2107ok : ∀ s : OrbitMatrix.Shift, Good 2107 s := by decide +kernel
private theorem row2108ok : ∀ s : OrbitMatrix.Shift, Good 2108 s := by decide +kernel
private theorem row2109ok : ∀ s : OrbitMatrix.Shift, Good 2109 s := by decide +kernel
private theorem row2110ok : ∀ s : OrbitMatrix.Shift, Good 2110 s := by decide +kernel
private theorem row2111ok : ∀ s : OrbitMatrix.Shift, Good 2111 s := by decide +kernel
theorem check2096 : ∀ i, 2096 ≤ i → i < 2112 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2096ok) (singleton row2097ok)) (joinRanges (singleton row2098ok) (singleton row2099ok))) (joinRanges (joinRanges (singleton row2100ok) (singleton row2101ok)) (joinRanges (singleton row2102ok) (singleton row2103ok)))) (joinRanges (joinRanges (joinRanges (singleton row2104ok) (singleton row2105ok)) (joinRanges (singleton row2106ok) (singleton row2107ok))) (joinRanges (joinRanges (singleton row2108ok) (singleton row2109ok)) (joinRanges (singleton row2110ok) (singleton row2111ok)))))
end Folkman.Solution.RoundTwo.Record
