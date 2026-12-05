import Folkman.Record.Checks.Check0080
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row176ok : ∀ s : OrbitMatrix.Shift, Good 176 s := by decide +kernel
private theorem row177ok : ∀ s : OrbitMatrix.Shift, Good 177 s := by decide +kernel
private theorem row178ok : ∀ s : OrbitMatrix.Shift, Good 178 s := by decide +kernel
private theorem row179ok : ∀ s : OrbitMatrix.Shift, Good 179 s := by decide +kernel
private theorem row180ok : ∀ s : OrbitMatrix.Shift, Good 180 s := by decide +kernel
private theorem row181ok : ∀ s : OrbitMatrix.Shift, Good 181 s := by decide +kernel
private theorem row182ok : ∀ s : OrbitMatrix.Shift, Good 182 s := by decide +kernel
private theorem row183ok : ∀ s : OrbitMatrix.Shift, Good 183 s := by decide +kernel
private theorem row184ok : ∀ s : OrbitMatrix.Shift, Good 184 s := by decide +kernel
private theorem row185ok : ∀ s : OrbitMatrix.Shift, Good 185 s := by decide +kernel
private theorem row186ok : ∀ s : OrbitMatrix.Shift, Good 186 s := by decide +kernel
private theorem row187ok : ∀ s : OrbitMatrix.Shift, Good 187 s := by decide +kernel
private theorem row188ok : ∀ s : OrbitMatrix.Shift, Good 188 s := by decide +kernel
private theorem row189ok : ∀ s : OrbitMatrix.Shift, Good 189 s := by decide +kernel
private theorem row190ok : ∀ s : OrbitMatrix.Shift, Good 190 s := by decide +kernel
private theorem row191ok : ∀ s : OrbitMatrix.Shift, Good 191 s := by decide +kernel
theorem check176 : ∀ i, 176 ≤ i → i < 192 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row176ok) (singleton row177ok)) (joinRanges (singleton row178ok) (singleton row179ok))) (joinRanges (joinRanges (singleton row180ok) (singleton row181ok)) (joinRanges (singleton row182ok) (singleton row183ok)))) (joinRanges (joinRanges (joinRanges (singleton row184ok) (singleton row185ok)) (joinRanges (singleton row186ok) (singleton row187ok))) (joinRanges (joinRanges (singleton row188ok) (singleton row189ok)) (joinRanges (singleton row190ok) (singleton row191ok)))))
end Folkman.Solution.RoundTwo.Record
