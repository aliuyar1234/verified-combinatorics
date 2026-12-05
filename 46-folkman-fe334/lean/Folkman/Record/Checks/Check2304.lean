import Folkman.Record.Checks.Check2208
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2304ok : ∀ s : OrbitMatrix.Shift, Good 2304 s := by decide +kernel
private theorem row2305ok : ∀ s : OrbitMatrix.Shift, Good 2305 s := by decide +kernel
private theorem row2306ok : ∀ s : OrbitMatrix.Shift, Good 2306 s := by decide +kernel
private theorem row2307ok : ∀ s : OrbitMatrix.Shift, Good 2307 s := by decide +kernel
private theorem row2308ok : ∀ s : OrbitMatrix.Shift, Good 2308 s := by decide +kernel
private theorem row2309ok : ∀ s : OrbitMatrix.Shift, Good 2309 s := by decide +kernel
private theorem row2310ok : ∀ s : OrbitMatrix.Shift, Good 2310 s := by decide +kernel
private theorem row2311ok : ∀ s : OrbitMatrix.Shift, Good 2311 s := by decide +kernel
private theorem row2312ok : ∀ s : OrbitMatrix.Shift, Good 2312 s := by decide +kernel
private theorem row2313ok : ∀ s : OrbitMatrix.Shift, Good 2313 s := by decide +kernel
private theorem row2314ok : ∀ s : OrbitMatrix.Shift, Good 2314 s := by decide +kernel
private theorem row2315ok : ∀ s : OrbitMatrix.Shift, Good 2315 s := by decide +kernel
private theorem row2316ok : ∀ s : OrbitMatrix.Shift, Good 2316 s := by decide +kernel
private theorem row2317ok : ∀ s : OrbitMatrix.Shift, Good 2317 s := by decide +kernel
private theorem row2318ok : ∀ s : OrbitMatrix.Shift, Good 2318 s := by decide +kernel
private theorem row2319ok : ∀ s : OrbitMatrix.Shift, Good 2319 s := by decide +kernel
theorem check2304 : ∀ i, 2304 ≤ i → i < 2320 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2304ok) (singleton row2305ok)) (joinRanges (singleton row2306ok) (singleton row2307ok))) (joinRanges (joinRanges (singleton row2308ok) (singleton row2309ok)) (joinRanges (singleton row2310ok) (singleton row2311ok)))) (joinRanges (joinRanges (joinRanges (singleton row2312ok) (singleton row2313ok)) (joinRanges (singleton row2314ok) (singleton row2315ok))) (joinRanges (joinRanges (singleton row2316ok) (singleton row2317ok)) (joinRanges (singleton row2318ok) (singleton row2319ok)))))
end Folkman.Solution.RoundTwo.Record
