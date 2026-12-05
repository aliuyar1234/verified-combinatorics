import Folkman.Record.Checks.Check2096
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2192ok : ∀ s : OrbitMatrix.Shift, Good 2192 s := by decide +kernel
private theorem row2193ok : ∀ s : OrbitMatrix.Shift, Good 2193 s := by decide +kernel
private theorem row2194ok : ∀ s : OrbitMatrix.Shift, Good 2194 s := by decide +kernel
private theorem row2195ok : ∀ s : OrbitMatrix.Shift, Good 2195 s := by decide +kernel
private theorem row2196ok : ∀ s : OrbitMatrix.Shift, Good 2196 s := by decide +kernel
private theorem row2197ok : ∀ s : OrbitMatrix.Shift, Good 2197 s := by decide +kernel
private theorem row2198ok : ∀ s : OrbitMatrix.Shift, Good 2198 s := by decide +kernel
private theorem row2199ok : ∀ s : OrbitMatrix.Shift, Good 2199 s := by decide +kernel
private theorem row2200ok : ∀ s : OrbitMatrix.Shift, Good 2200 s := by decide +kernel
private theorem row2201ok : ∀ s : OrbitMatrix.Shift, Good 2201 s := by decide +kernel
private theorem row2202ok : ∀ s : OrbitMatrix.Shift, Good 2202 s := by decide +kernel
private theorem row2203ok : ∀ s : OrbitMatrix.Shift, Good 2203 s := by decide +kernel
private theorem row2204ok : ∀ s : OrbitMatrix.Shift, Good 2204 s := by decide +kernel
private theorem row2205ok : ∀ s : OrbitMatrix.Shift, Good 2205 s := by decide +kernel
private theorem row2206ok : ∀ s : OrbitMatrix.Shift, Good 2206 s := by decide +kernel
private theorem row2207ok : ∀ s : OrbitMatrix.Shift, Good 2207 s := by decide +kernel
theorem check2192 : ∀ i, 2192 ≤ i → i < 2208 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2192ok) (singleton row2193ok)) (joinRanges (singleton row2194ok) (singleton row2195ok))) (joinRanges (joinRanges (singleton row2196ok) (singleton row2197ok)) (joinRanges (singleton row2198ok) (singleton row2199ok)))) (joinRanges (joinRanges (joinRanges (singleton row2200ok) (singleton row2201ok)) (joinRanges (singleton row2202ok) (singleton row2203ok))) (joinRanges (joinRanges (singleton row2204ok) (singleton row2205ok)) (joinRanges (singleton row2206ok) (singleton row2207ok)))))
end Folkman.Solution.RoundTwo.Record
