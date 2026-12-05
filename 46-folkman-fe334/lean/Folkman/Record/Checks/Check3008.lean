import Folkman.Record.Checks.Check2912
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3008ok : ∀ s : OrbitMatrix.Shift, Good 3008 s := by decide +kernel
private theorem row3009ok : ∀ s : OrbitMatrix.Shift, Good 3009 s := by decide +kernel
private theorem row3010ok : ∀ s : OrbitMatrix.Shift, Good 3010 s := by decide +kernel
private theorem row3011ok : ∀ s : OrbitMatrix.Shift, Good 3011 s := by decide +kernel
private theorem row3012ok : ∀ s : OrbitMatrix.Shift, Good 3012 s := by decide +kernel
private theorem row3013ok : ∀ s : OrbitMatrix.Shift, Good 3013 s := by decide +kernel
private theorem row3014ok : ∀ s : OrbitMatrix.Shift, Good 3014 s := by decide +kernel
private theorem row3015ok : ∀ s : OrbitMatrix.Shift, Good 3015 s := by decide +kernel
private theorem row3016ok : ∀ s : OrbitMatrix.Shift, Good 3016 s := by decide +kernel
private theorem row3017ok : ∀ s : OrbitMatrix.Shift, Good 3017 s := by decide +kernel
private theorem row3018ok : ∀ s : OrbitMatrix.Shift, Good 3018 s := by decide +kernel
private theorem row3019ok : ∀ s : OrbitMatrix.Shift, Good 3019 s := by decide +kernel
private theorem row3020ok : ∀ s : OrbitMatrix.Shift, Good 3020 s := by decide +kernel
private theorem row3021ok : ∀ s : OrbitMatrix.Shift, Good 3021 s := by decide +kernel
private theorem row3022ok : ∀ s : OrbitMatrix.Shift, Good 3022 s := by decide +kernel
private theorem row3023ok : ∀ s : OrbitMatrix.Shift, Good 3023 s := by decide +kernel
theorem check3008 : ∀ i, 3008 ≤ i → i < 3024 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3008ok) (singleton row3009ok)) (joinRanges (singleton row3010ok) (singleton row3011ok))) (joinRanges (joinRanges (singleton row3012ok) (singleton row3013ok)) (joinRanges (singleton row3014ok) (singleton row3015ok)))) (joinRanges (joinRanges (joinRanges (singleton row3016ok) (singleton row3017ok)) (joinRanges (singleton row3018ok) (singleton row3019ok))) (joinRanges (joinRanges (singleton row3020ok) (singleton row3021ok)) (joinRanges (singleton row3022ok) (singleton row3023ok)))))
end Folkman.Solution.RoundTwo.Record
