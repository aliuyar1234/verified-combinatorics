import Folkman.Record.Checks.Check0064
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row160ok : ∀ s : OrbitMatrix.Shift, Good 160 s := by decide +kernel
private theorem row161ok : ∀ s : OrbitMatrix.Shift, Good 161 s := by decide +kernel
private theorem row162ok : ∀ s : OrbitMatrix.Shift, Good 162 s := by decide +kernel
private theorem row163ok : ∀ s : OrbitMatrix.Shift, Good 163 s := by decide +kernel
private theorem row164ok : ∀ s : OrbitMatrix.Shift, Good 164 s := by decide +kernel
private theorem row165ok : ∀ s : OrbitMatrix.Shift, Good 165 s := by decide +kernel
private theorem row166ok : ∀ s : OrbitMatrix.Shift, Good 166 s := by decide +kernel
private theorem row167ok : ∀ s : OrbitMatrix.Shift, Good 167 s := by decide +kernel
private theorem row168ok : ∀ s : OrbitMatrix.Shift, Good 168 s := by decide +kernel
private theorem row169ok : ∀ s : OrbitMatrix.Shift, Good 169 s := by decide +kernel
private theorem row170ok : ∀ s : OrbitMatrix.Shift, Good 170 s := by decide +kernel
private theorem row171ok : ∀ s : OrbitMatrix.Shift, Good 171 s := by decide +kernel
private theorem row172ok : ∀ s : OrbitMatrix.Shift, Good 172 s := by decide +kernel
private theorem row173ok : ∀ s : OrbitMatrix.Shift, Good 173 s := by decide +kernel
private theorem row174ok : ∀ s : OrbitMatrix.Shift, Good 174 s := by decide +kernel
private theorem row175ok : ∀ s : OrbitMatrix.Shift, Good 175 s := by decide +kernel
theorem check160 : ∀ i, 160 ≤ i → i < 176 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row160ok) (singleton row161ok)) (joinRanges (singleton row162ok) (singleton row163ok))) (joinRanges (joinRanges (singleton row164ok) (singleton row165ok)) (joinRanges (singleton row166ok) (singleton row167ok)))) (joinRanges (joinRanges (joinRanges (singleton row168ok) (singleton row169ok)) (joinRanges (singleton row170ok) (singleton row171ok))) (joinRanges (joinRanges (singleton row172ok) (singleton row173ok)) (joinRanges (singleton row174ok) (singleton row175ok)))))
end Folkman.Solution.RoundTwo.Record
