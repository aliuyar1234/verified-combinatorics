import Folkman.Record.Checks.Check2160
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2256ok : ∀ s : OrbitMatrix.Shift, Good 2256 s := by decide +kernel
private theorem row2257ok : ∀ s : OrbitMatrix.Shift, Good 2257 s := by decide +kernel
private theorem row2258ok : ∀ s : OrbitMatrix.Shift, Good 2258 s := by decide +kernel
private theorem row2259ok : ∀ s : OrbitMatrix.Shift, Good 2259 s := by decide +kernel
private theorem row2260ok : ∀ s : OrbitMatrix.Shift, Good 2260 s := by decide +kernel
private theorem row2261ok : ∀ s : OrbitMatrix.Shift, Good 2261 s := by decide +kernel
private theorem row2262ok : ∀ s : OrbitMatrix.Shift, Good 2262 s := by decide +kernel
private theorem row2263ok : ∀ s : OrbitMatrix.Shift, Good 2263 s := by decide +kernel
private theorem row2264ok : ∀ s : OrbitMatrix.Shift, Good 2264 s := by decide +kernel
private theorem row2265ok : ∀ s : OrbitMatrix.Shift, Good 2265 s := by decide +kernel
private theorem row2266ok : ∀ s : OrbitMatrix.Shift, Good 2266 s := by decide +kernel
private theorem row2267ok : ∀ s : OrbitMatrix.Shift, Good 2267 s := by decide +kernel
private theorem row2268ok : ∀ s : OrbitMatrix.Shift, Good 2268 s := by decide +kernel
private theorem row2269ok : ∀ s : OrbitMatrix.Shift, Good 2269 s := by decide +kernel
private theorem row2270ok : ∀ s : OrbitMatrix.Shift, Good 2270 s := by decide +kernel
private theorem row2271ok : ∀ s : OrbitMatrix.Shift, Good 2271 s := by decide +kernel
theorem check2256 : ∀ i, 2256 ≤ i → i < 2272 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2256ok) (singleton row2257ok)) (joinRanges (singleton row2258ok) (singleton row2259ok))) (joinRanges (joinRanges (singleton row2260ok) (singleton row2261ok)) (joinRanges (singleton row2262ok) (singleton row2263ok)))) (joinRanges (joinRanges (joinRanges (singleton row2264ok) (singleton row2265ok)) (joinRanges (singleton row2266ok) (singleton row2267ok))) (joinRanges (joinRanges (singleton row2268ok) (singleton row2269ok)) (joinRanges (singleton row2270ok) (singleton row2271ok)))))
end Folkman.Solution.RoundTwo.Record
