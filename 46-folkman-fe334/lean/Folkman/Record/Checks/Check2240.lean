import Folkman.Record.Checks.Check2144
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2240ok : ∀ s : OrbitMatrix.Shift, Good 2240 s := by decide +kernel
private theorem row2241ok : ∀ s : OrbitMatrix.Shift, Good 2241 s := by decide +kernel
private theorem row2242ok : ∀ s : OrbitMatrix.Shift, Good 2242 s := by decide +kernel
private theorem row2243ok : ∀ s : OrbitMatrix.Shift, Good 2243 s := by decide +kernel
private theorem row2244ok : ∀ s : OrbitMatrix.Shift, Good 2244 s := by decide +kernel
private theorem row2245ok : ∀ s : OrbitMatrix.Shift, Good 2245 s := by decide +kernel
private theorem row2246ok : ∀ s : OrbitMatrix.Shift, Good 2246 s := by decide +kernel
private theorem row2247ok : ∀ s : OrbitMatrix.Shift, Good 2247 s := by decide +kernel
private theorem row2248ok : ∀ s : OrbitMatrix.Shift, Good 2248 s := by decide +kernel
private theorem row2249ok : ∀ s : OrbitMatrix.Shift, Good 2249 s := by decide +kernel
private theorem row2250ok : ∀ s : OrbitMatrix.Shift, Good 2250 s := by decide +kernel
private theorem row2251ok : ∀ s : OrbitMatrix.Shift, Good 2251 s := by decide +kernel
private theorem row2252ok : ∀ s : OrbitMatrix.Shift, Good 2252 s := by decide +kernel
private theorem row2253ok : ∀ s : OrbitMatrix.Shift, Good 2253 s := by decide +kernel
private theorem row2254ok : ∀ s : OrbitMatrix.Shift, Good 2254 s := by decide +kernel
private theorem row2255ok : ∀ s : OrbitMatrix.Shift, Good 2255 s := by decide +kernel
theorem check2240 : ∀ i, 2240 ≤ i → i < 2256 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2240ok) (singleton row2241ok)) (joinRanges (singleton row2242ok) (singleton row2243ok))) (joinRanges (joinRanges (singleton row2244ok) (singleton row2245ok)) (joinRanges (singleton row2246ok) (singleton row2247ok)))) (joinRanges (joinRanges (joinRanges (singleton row2248ok) (singleton row2249ok)) (joinRanges (singleton row2250ok) (singleton row2251ok))) (joinRanges (joinRanges (singleton row2252ok) (singleton row2253ok)) (joinRanges (singleton row2254ok) (singleton row2255ok)))))
end Folkman.Solution.RoundTwo.Record
