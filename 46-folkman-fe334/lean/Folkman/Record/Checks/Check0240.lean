import Folkman.Record.Checks.Check0144
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row240ok : ∀ s : OrbitMatrix.Shift, Good 240 s := by decide +kernel
private theorem row241ok : ∀ s : OrbitMatrix.Shift, Good 241 s := by decide +kernel
private theorem row242ok : ∀ s : OrbitMatrix.Shift, Good 242 s := by decide +kernel
private theorem row243ok : ∀ s : OrbitMatrix.Shift, Good 243 s := by decide +kernel
private theorem row244ok : ∀ s : OrbitMatrix.Shift, Good 244 s := by decide +kernel
private theorem row245ok : ∀ s : OrbitMatrix.Shift, Good 245 s := by decide +kernel
private theorem row246ok : ∀ s : OrbitMatrix.Shift, Good 246 s := by decide +kernel
private theorem row247ok : ∀ s : OrbitMatrix.Shift, Good 247 s := by decide +kernel
private theorem row248ok : ∀ s : OrbitMatrix.Shift, Good 248 s := by decide +kernel
private theorem row249ok : ∀ s : OrbitMatrix.Shift, Good 249 s := by decide +kernel
private theorem row250ok : ∀ s : OrbitMatrix.Shift, Good 250 s := by decide +kernel
private theorem row251ok : ∀ s : OrbitMatrix.Shift, Good 251 s := by decide +kernel
private theorem row252ok : ∀ s : OrbitMatrix.Shift, Good 252 s := by decide +kernel
private theorem row253ok : ∀ s : OrbitMatrix.Shift, Good 253 s := by decide +kernel
private theorem row254ok : ∀ s : OrbitMatrix.Shift, Good 254 s := by decide +kernel
private theorem row255ok : ∀ s : OrbitMatrix.Shift, Good 255 s := by decide +kernel
theorem check240 : ∀ i, 240 ≤ i → i < 256 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row240ok) (singleton row241ok)) (joinRanges (singleton row242ok) (singleton row243ok))) (joinRanges (joinRanges (singleton row244ok) (singleton row245ok)) (joinRanges (singleton row246ok) (singleton row247ok)))) (joinRanges (joinRanges (joinRanges (singleton row248ok) (singleton row249ok)) (joinRanges (singleton row250ok) (singleton row251ok))) (joinRanges (joinRanges (singleton row252ok) (singleton row253ok)) (joinRanges (singleton row254ok) (singleton row255ok)))))
end Folkman.Solution.RoundTwo.Record
