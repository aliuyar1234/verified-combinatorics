import Folkman.Record.Checks.Check3056
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3152ok : ∀ s : OrbitMatrix.Shift, Good 3152 s := by decide +kernel
private theorem row3153ok : ∀ s : OrbitMatrix.Shift, Good 3153 s := by decide +kernel
private theorem row3154ok : ∀ s : OrbitMatrix.Shift, Good 3154 s := by decide +kernel
private theorem row3155ok : ∀ s : OrbitMatrix.Shift, Good 3155 s := by decide +kernel
private theorem row3156ok : ∀ s : OrbitMatrix.Shift, Good 3156 s := by decide +kernel
private theorem row3157ok : ∀ s : OrbitMatrix.Shift, Good 3157 s := by decide +kernel
private theorem row3158ok : ∀ s : OrbitMatrix.Shift, Good 3158 s := by decide +kernel
private theorem row3159ok : ∀ s : OrbitMatrix.Shift, Good 3159 s := by decide +kernel
private theorem row3160ok : ∀ s : OrbitMatrix.Shift, Good 3160 s := by decide +kernel
private theorem row3161ok : ∀ s : OrbitMatrix.Shift, Good 3161 s := by decide +kernel
private theorem row3162ok : ∀ s : OrbitMatrix.Shift, Good 3162 s := by decide +kernel
private theorem row3163ok : ∀ s : OrbitMatrix.Shift, Good 3163 s := by decide +kernel
private theorem row3164ok : ∀ s : OrbitMatrix.Shift, Good 3164 s := by decide +kernel
private theorem row3165ok : ∀ s : OrbitMatrix.Shift, Good 3165 s := by decide +kernel
private theorem row3166ok : ∀ s : OrbitMatrix.Shift, Good 3166 s := by decide +kernel
private theorem row3167ok : ∀ s : OrbitMatrix.Shift, Good 3167 s := by decide +kernel
theorem check3152 : ∀ i, 3152 ≤ i → i < 3168 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3152ok) (singleton row3153ok)) (joinRanges (singleton row3154ok) (singleton row3155ok))) (joinRanges (joinRanges (singleton row3156ok) (singleton row3157ok)) (joinRanges (singleton row3158ok) (singleton row3159ok)))) (joinRanges (joinRanges (joinRanges (singleton row3160ok) (singleton row3161ok)) (joinRanges (singleton row3162ok) (singleton row3163ok))) (joinRanges (joinRanges (singleton row3164ok) (singleton row3165ok)) (joinRanges (singleton row3166ok) (singleton row3167ok)))))
end Folkman.Solution.RoundTwo.Record
