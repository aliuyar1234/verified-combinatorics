import Folkman.Record.Checks.Check2128
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2224ok : ∀ s : OrbitMatrix.Shift, Good 2224 s := by decide +kernel
private theorem row2225ok : ∀ s : OrbitMatrix.Shift, Good 2225 s := by decide +kernel
private theorem row2226ok : ∀ s : OrbitMatrix.Shift, Good 2226 s := by decide +kernel
private theorem row2227ok : ∀ s : OrbitMatrix.Shift, Good 2227 s := by decide +kernel
private theorem row2228ok : ∀ s : OrbitMatrix.Shift, Good 2228 s := by decide +kernel
private theorem row2229ok : ∀ s : OrbitMatrix.Shift, Good 2229 s := by decide +kernel
private theorem row2230ok : ∀ s : OrbitMatrix.Shift, Good 2230 s := by decide +kernel
private theorem row2231ok : ∀ s : OrbitMatrix.Shift, Good 2231 s := by decide +kernel
private theorem row2232ok : ∀ s : OrbitMatrix.Shift, Good 2232 s := by decide +kernel
private theorem row2233ok : ∀ s : OrbitMatrix.Shift, Good 2233 s := by decide +kernel
private theorem row2234ok : ∀ s : OrbitMatrix.Shift, Good 2234 s := by decide +kernel
private theorem row2235ok : ∀ s : OrbitMatrix.Shift, Good 2235 s := by decide +kernel
private theorem row2236ok : ∀ s : OrbitMatrix.Shift, Good 2236 s := by decide +kernel
private theorem row2237ok : ∀ s : OrbitMatrix.Shift, Good 2237 s := by decide +kernel
private theorem row2238ok : ∀ s : OrbitMatrix.Shift, Good 2238 s := by decide +kernel
private theorem row2239ok : ∀ s : OrbitMatrix.Shift, Good 2239 s := by decide +kernel
theorem check2224 : ∀ i, 2224 ≤ i → i < 2240 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2224ok) (singleton row2225ok)) (joinRanges (singleton row2226ok) (singleton row2227ok))) (joinRanges (joinRanges (singleton row2228ok) (singleton row2229ok)) (joinRanges (singleton row2230ok) (singleton row2231ok)))) (joinRanges (joinRanges (joinRanges (singleton row2232ok) (singleton row2233ok)) (joinRanges (singleton row2234ok) (singleton row2235ok))) (joinRanges (joinRanges (singleton row2236ok) (singleton row2237ok)) (joinRanges (singleton row2238ok) (singleton row2239ok)))))
end Folkman.Solution.RoundTwo.Record
