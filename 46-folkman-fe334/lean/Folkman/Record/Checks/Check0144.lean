import Folkman.Record.Checks.Check0048
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row144ok : ∀ s : OrbitMatrix.Shift, Good 144 s := by decide +kernel
private theorem row145ok : ∀ s : OrbitMatrix.Shift, Good 145 s := by decide +kernel
private theorem row146ok : ∀ s : OrbitMatrix.Shift, Good 146 s := by decide +kernel
private theorem row147ok : ∀ s : OrbitMatrix.Shift, Good 147 s := by decide +kernel
private theorem row148ok : ∀ s : OrbitMatrix.Shift, Good 148 s := by decide +kernel
private theorem row149ok : ∀ s : OrbitMatrix.Shift, Good 149 s := by decide +kernel
private theorem row150ok : ∀ s : OrbitMatrix.Shift, Good 150 s := by decide +kernel
private theorem row151ok : ∀ s : OrbitMatrix.Shift, Good 151 s := by decide +kernel
private theorem row152ok : ∀ s : OrbitMatrix.Shift, Good 152 s := by decide +kernel
private theorem row153ok : ∀ s : OrbitMatrix.Shift, Good 153 s := by decide +kernel
private theorem row154ok : ∀ s : OrbitMatrix.Shift, Good 154 s := by decide +kernel
private theorem row155ok : ∀ s : OrbitMatrix.Shift, Good 155 s := by decide +kernel
private theorem row156ok : ∀ s : OrbitMatrix.Shift, Good 156 s := by decide +kernel
private theorem row157ok : ∀ s : OrbitMatrix.Shift, Good 157 s := by decide +kernel
private theorem row158ok : ∀ s : OrbitMatrix.Shift, Good 158 s := by decide +kernel
private theorem row159ok : ∀ s : OrbitMatrix.Shift, Good 159 s := by decide +kernel
theorem check144 : ∀ i, 144 ≤ i → i < 160 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row144ok) (singleton row145ok)) (joinRanges (singleton row146ok) (singleton row147ok))) (joinRanges (joinRanges (singleton row148ok) (singleton row149ok)) (joinRanges (singleton row150ok) (singleton row151ok)))) (joinRanges (joinRanges (joinRanges (singleton row152ok) (singleton row153ok)) (joinRanges (singleton row154ok) (singleton row155ok))) (joinRanges (joinRanges (singleton row156ok) (singleton row157ok)) (joinRanges (singleton row158ok) (singleton row159ok)))))
end Folkman.Solution.RoundTwo.Record
