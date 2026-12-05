import Folkman.Record.Checks.Check2080
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2176ok : ∀ s : OrbitMatrix.Shift, Good 2176 s := by decide +kernel
private theorem row2177ok : ∀ s : OrbitMatrix.Shift, Good 2177 s := by decide +kernel
private theorem row2178ok : ∀ s : OrbitMatrix.Shift, Good 2178 s := by decide +kernel
private theorem row2179ok : ∀ s : OrbitMatrix.Shift, Good 2179 s := by decide +kernel
private theorem row2180ok : ∀ s : OrbitMatrix.Shift, Good 2180 s := by decide +kernel
private theorem row2181ok : ∀ s : OrbitMatrix.Shift, Good 2181 s := by decide +kernel
private theorem row2182ok : ∀ s : OrbitMatrix.Shift, Good 2182 s := by decide +kernel
private theorem row2183ok : ∀ s : OrbitMatrix.Shift, Good 2183 s := by decide +kernel
private theorem row2184ok : ∀ s : OrbitMatrix.Shift, Good 2184 s := by decide +kernel
private theorem row2185ok : ∀ s : OrbitMatrix.Shift, Good 2185 s := by decide +kernel
private theorem row2186ok : ∀ s : OrbitMatrix.Shift, Good 2186 s := by decide +kernel
private theorem row2187ok : ∀ s : OrbitMatrix.Shift, Good 2187 s := by decide +kernel
private theorem row2188ok : ∀ s : OrbitMatrix.Shift, Good 2188 s := by decide +kernel
private theorem row2189ok : ∀ s : OrbitMatrix.Shift, Good 2189 s := by decide +kernel
private theorem row2190ok : ∀ s : OrbitMatrix.Shift, Good 2190 s := by decide +kernel
private theorem row2191ok : ∀ s : OrbitMatrix.Shift, Good 2191 s := by decide +kernel
theorem check2176 : ∀ i, 2176 ≤ i → i < 2192 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2176ok) (singleton row2177ok)) (joinRanges (singleton row2178ok) (singleton row2179ok))) (joinRanges (joinRanges (singleton row2180ok) (singleton row2181ok)) (joinRanges (singleton row2182ok) (singleton row2183ok)))) (joinRanges (joinRanges (joinRanges (singleton row2184ok) (singleton row2185ok)) (joinRanges (singleton row2186ok) (singleton row2187ok))) (joinRanges (joinRanges (singleton row2188ok) (singleton row2189ok)) (joinRanges (singleton row2190ok) (singleton row2191ok)))))
end Folkman.Solution.RoundTwo.Record
