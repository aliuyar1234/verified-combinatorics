import Folkman.Record.Checks.Check0208
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row304ok : ∀ s : OrbitMatrix.Shift, Good 304 s := by decide +kernel
private theorem row305ok : ∀ s : OrbitMatrix.Shift, Good 305 s := by decide +kernel
private theorem row306ok : ∀ s : OrbitMatrix.Shift, Good 306 s := by decide +kernel
private theorem row307ok : ∀ s : OrbitMatrix.Shift, Good 307 s := by decide +kernel
private theorem row308ok : ∀ s : OrbitMatrix.Shift, Good 308 s := by decide +kernel
private theorem row309ok : ∀ s : OrbitMatrix.Shift, Good 309 s := by decide +kernel
private theorem row310ok : ∀ s : OrbitMatrix.Shift, Good 310 s := by decide +kernel
private theorem row311ok : ∀ s : OrbitMatrix.Shift, Good 311 s := by decide +kernel
private theorem row312ok : ∀ s : OrbitMatrix.Shift, Good 312 s := by decide +kernel
private theorem row313ok : ∀ s : OrbitMatrix.Shift, Good 313 s := by decide +kernel
private theorem row314ok : ∀ s : OrbitMatrix.Shift, Good 314 s := by decide +kernel
private theorem row315ok : ∀ s : OrbitMatrix.Shift, Good 315 s := by decide +kernel
private theorem row316ok : ∀ s : OrbitMatrix.Shift, Good 316 s := by decide +kernel
private theorem row317ok : ∀ s : OrbitMatrix.Shift, Good 317 s := by decide +kernel
private theorem row318ok : ∀ s : OrbitMatrix.Shift, Good 318 s := by decide +kernel
private theorem row319ok : ∀ s : OrbitMatrix.Shift, Good 319 s := by decide +kernel
theorem check304 : ∀ i, 304 ≤ i → i < 320 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row304ok) (singleton row305ok)) (joinRanges (singleton row306ok) (singleton row307ok))) (joinRanges (joinRanges (singleton row308ok) (singleton row309ok)) (joinRanges (singleton row310ok) (singleton row311ok)))) (joinRanges (joinRanges (joinRanges (singleton row312ok) (singleton row313ok)) (joinRanges (singleton row314ok) (singleton row315ok))) (joinRanges (joinRanges (singleton row316ok) (singleton row317ok)) (joinRanges (singleton row318ok) (singleton row319ok)))))
end Folkman.Solution.RoundTwo.Record
