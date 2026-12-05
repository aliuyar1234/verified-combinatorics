import Folkman.Record.Checks.Check2032
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2128ok : ∀ s : OrbitMatrix.Shift, Good 2128 s := by decide +kernel
private theorem row2129ok : ∀ s : OrbitMatrix.Shift, Good 2129 s := by decide +kernel
private theorem row2130ok : ∀ s : OrbitMatrix.Shift, Good 2130 s := by decide +kernel
private theorem row2131ok : ∀ s : OrbitMatrix.Shift, Good 2131 s := by decide +kernel
private theorem row2132ok : ∀ s : OrbitMatrix.Shift, Good 2132 s := by decide +kernel
private theorem row2133ok : ∀ s : OrbitMatrix.Shift, Good 2133 s := by decide +kernel
private theorem row2134ok : ∀ s : OrbitMatrix.Shift, Good 2134 s := by decide +kernel
private theorem row2135ok : ∀ s : OrbitMatrix.Shift, Good 2135 s := by decide +kernel
private theorem row2136ok : ∀ s : OrbitMatrix.Shift, Good 2136 s := by decide +kernel
private theorem row2137ok : ∀ s : OrbitMatrix.Shift, Good 2137 s := by decide +kernel
private theorem row2138ok : ∀ s : OrbitMatrix.Shift, Good 2138 s := by decide +kernel
private theorem row2139ok : ∀ s : OrbitMatrix.Shift, Good 2139 s := by decide +kernel
private theorem row2140ok : ∀ s : OrbitMatrix.Shift, Good 2140 s := by decide +kernel
private theorem row2141ok : ∀ s : OrbitMatrix.Shift, Good 2141 s := by decide +kernel
private theorem row2142ok : ∀ s : OrbitMatrix.Shift, Good 2142 s := by decide +kernel
private theorem row2143ok : ∀ s : OrbitMatrix.Shift, Good 2143 s := by decide +kernel
theorem check2128 : ∀ i, 2128 ≤ i → i < 2144 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2128ok) (singleton row2129ok)) (joinRanges (singleton row2130ok) (singleton row2131ok))) (joinRanges (joinRanges (singleton row2132ok) (singleton row2133ok)) (joinRanges (singleton row2134ok) (singleton row2135ok)))) (joinRanges (joinRanges (joinRanges (singleton row2136ok) (singleton row2137ok)) (joinRanges (singleton row2138ok) (singleton row2139ok))) (joinRanges (joinRanges (singleton row2140ok) (singleton row2141ok)) (joinRanges (singleton row2142ok) (singleton row2143ok)))))
end Folkman.Solution.RoundTwo.Record
