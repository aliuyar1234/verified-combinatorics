import Folkman.Record.Checks.Check2048
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2144ok : ∀ s : OrbitMatrix.Shift, Good 2144 s := by decide +kernel
private theorem row2145ok : ∀ s : OrbitMatrix.Shift, Good 2145 s := by decide +kernel
private theorem row2146ok : ∀ s : OrbitMatrix.Shift, Good 2146 s := by decide +kernel
private theorem row2147ok : ∀ s : OrbitMatrix.Shift, Good 2147 s := by decide +kernel
private theorem row2148ok : ∀ s : OrbitMatrix.Shift, Good 2148 s := by decide +kernel
private theorem row2149ok : ∀ s : OrbitMatrix.Shift, Good 2149 s := by decide +kernel
private theorem row2150ok : ∀ s : OrbitMatrix.Shift, Good 2150 s := by decide +kernel
private theorem row2151ok : ∀ s : OrbitMatrix.Shift, Good 2151 s := by decide +kernel
private theorem row2152ok : ∀ s : OrbitMatrix.Shift, Good 2152 s := by decide +kernel
private theorem row2153ok : ∀ s : OrbitMatrix.Shift, Good 2153 s := by decide +kernel
private theorem row2154ok : ∀ s : OrbitMatrix.Shift, Good 2154 s := by decide +kernel
private theorem row2155ok : ∀ s : OrbitMatrix.Shift, Good 2155 s := by decide +kernel
private theorem row2156ok : ∀ s : OrbitMatrix.Shift, Good 2156 s := by decide +kernel
private theorem row2157ok : ∀ s : OrbitMatrix.Shift, Good 2157 s := by decide +kernel
private theorem row2158ok : ∀ s : OrbitMatrix.Shift, Good 2158 s := by decide +kernel
private theorem row2159ok : ∀ s : OrbitMatrix.Shift, Good 2159 s := by decide +kernel
theorem check2144 : ∀ i, 2144 ≤ i → i < 2160 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2144ok) (singleton row2145ok)) (joinRanges (singleton row2146ok) (singleton row2147ok))) (joinRanges (joinRanges (singleton row2148ok) (singleton row2149ok)) (joinRanges (singleton row2150ok) (singleton row2151ok)))) (joinRanges (joinRanges (joinRanges (singleton row2152ok) (singleton row2153ok)) (joinRanges (singleton row2154ok) (singleton row2155ok))) (joinRanges (joinRanges (singleton row2156ok) (singleton row2157ok)) (joinRanges (singleton row2158ok) (singleton row2159ok)))))
end Folkman.Solution.RoundTwo.Record
