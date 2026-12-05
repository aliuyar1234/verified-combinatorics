import Folkman.Record.Checks.Check0096
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row192ok : ∀ s : OrbitMatrix.Shift, Good 192 s := by decide +kernel
private theorem row193ok : ∀ s : OrbitMatrix.Shift, Good 193 s := by decide +kernel
private theorem row194ok : ∀ s : OrbitMatrix.Shift, Good 194 s := by decide +kernel
private theorem row195ok : ∀ s : OrbitMatrix.Shift, Good 195 s := by decide +kernel
private theorem row196ok : ∀ s : OrbitMatrix.Shift, Good 196 s := by decide +kernel
private theorem row197ok : ∀ s : OrbitMatrix.Shift, Good 197 s := by decide +kernel
private theorem row198ok : ∀ s : OrbitMatrix.Shift, Good 198 s := by decide +kernel
private theorem row199ok : ∀ s : OrbitMatrix.Shift, Good 199 s := by decide +kernel
private theorem row200ok : ∀ s : OrbitMatrix.Shift, Good 200 s := by decide +kernel
private theorem row201ok : ∀ s : OrbitMatrix.Shift, Good 201 s := by decide +kernel
private theorem row202ok : ∀ s : OrbitMatrix.Shift, Good 202 s := by decide +kernel
private theorem row203ok : ∀ s : OrbitMatrix.Shift, Good 203 s := by decide +kernel
private theorem row204ok : ∀ s : OrbitMatrix.Shift, Good 204 s := by decide +kernel
private theorem row205ok : ∀ s : OrbitMatrix.Shift, Good 205 s := by decide +kernel
private theorem row206ok : ∀ s : OrbitMatrix.Shift, Good 206 s := by decide +kernel
private theorem row207ok : ∀ s : OrbitMatrix.Shift, Good 207 s := by decide +kernel
theorem check192 : ∀ i, 192 ≤ i → i < 208 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row192ok) (singleton row193ok)) (joinRanges (singleton row194ok) (singleton row195ok))) (joinRanges (joinRanges (singleton row196ok) (singleton row197ok)) (joinRanges (singleton row198ok) (singleton row199ok)))) (joinRanges (joinRanges (joinRanges (singleton row200ok) (singleton row201ok)) (joinRanges (singleton row202ok) (singleton row203ok))) (joinRanges (joinRanges (singleton row204ok) (singleton row205ok)) (joinRanges (singleton row206ok) (singleton row207ok)))))
end Folkman.Solution.RoundTwo.Record
