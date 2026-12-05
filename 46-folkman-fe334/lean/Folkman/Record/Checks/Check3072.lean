import Folkman.Record.Checks.Check2976
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row3072ok : ∀ s : OrbitMatrix.Shift, Good 3072 s := by decide +kernel
private theorem row3073ok : ∀ s : OrbitMatrix.Shift, Good 3073 s := by decide +kernel
private theorem row3074ok : ∀ s : OrbitMatrix.Shift, Good 3074 s := by decide +kernel
private theorem row3075ok : ∀ s : OrbitMatrix.Shift, Good 3075 s := by decide +kernel
private theorem row3076ok : ∀ s : OrbitMatrix.Shift, Good 3076 s := by decide +kernel
private theorem row3077ok : ∀ s : OrbitMatrix.Shift, Good 3077 s := by decide +kernel
private theorem row3078ok : ∀ s : OrbitMatrix.Shift, Good 3078 s := by decide +kernel
private theorem row3079ok : ∀ s : OrbitMatrix.Shift, Good 3079 s := by decide +kernel
private theorem row3080ok : ∀ s : OrbitMatrix.Shift, Good 3080 s := by decide +kernel
private theorem row3081ok : ∀ s : OrbitMatrix.Shift, Good 3081 s := by decide +kernel
private theorem row3082ok : ∀ s : OrbitMatrix.Shift, Good 3082 s := by decide +kernel
private theorem row3083ok : ∀ s : OrbitMatrix.Shift, Good 3083 s := by decide +kernel
private theorem row3084ok : ∀ s : OrbitMatrix.Shift, Good 3084 s := by decide +kernel
private theorem row3085ok : ∀ s : OrbitMatrix.Shift, Good 3085 s := by decide +kernel
private theorem row3086ok : ∀ s : OrbitMatrix.Shift, Good 3086 s := by decide +kernel
private theorem row3087ok : ∀ s : OrbitMatrix.Shift, Good 3087 s := by decide +kernel
theorem check3072 : ∀ i, 3072 ≤ i → i < 3088 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row3072ok) (singleton row3073ok)) (joinRanges (singleton row3074ok) (singleton row3075ok))) (joinRanges (joinRanges (singleton row3076ok) (singleton row3077ok)) (joinRanges (singleton row3078ok) (singleton row3079ok)))) (joinRanges (joinRanges (joinRanges (singleton row3080ok) (singleton row3081ok)) (joinRanges (singleton row3082ok) (singleton row3083ok))) (joinRanges (joinRanges (singleton row3084ok) (singleton row3085ok)) (joinRanges (singleton row3086ok) (singleton row3087ok)))))
end Folkman.Solution.RoundTwo.Record
