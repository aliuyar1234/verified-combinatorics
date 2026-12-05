import Folkman.Record.Checks.Check2112
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2208ok : ∀ s : OrbitMatrix.Shift, Good 2208 s := by decide +kernel
private theorem row2209ok : ∀ s : OrbitMatrix.Shift, Good 2209 s := by decide +kernel
private theorem row2210ok : ∀ s : OrbitMatrix.Shift, Good 2210 s := by decide +kernel
private theorem row2211ok : ∀ s : OrbitMatrix.Shift, Good 2211 s := by decide +kernel
private theorem row2212ok : ∀ s : OrbitMatrix.Shift, Good 2212 s := by decide +kernel
private theorem row2213ok : ∀ s : OrbitMatrix.Shift, Good 2213 s := by decide +kernel
private theorem row2214ok : ∀ s : OrbitMatrix.Shift, Good 2214 s := by decide +kernel
private theorem row2215ok : ∀ s : OrbitMatrix.Shift, Good 2215 s := by decide +kernel
private theorem row2216ok : ∀ s : OrbitMatrix.Shift, Good 2216 s := by decide +kernel
private theorem row2217ok : ∀ s : OrbitMatrix.Shift, Good 2217 s := by decide +kernel
private theorem row2218ok : ∀ s : OrbitMatrix.Shift, Good 2218 s := by decide +kernel
private theorem row2219ok : ∀ s : OrbitMatrix.Shift, Good 2219 s := by decide +kernel
private theorem row2220ok : ∀ s : OrbitMatrix.Shift, Good 2220 s := by decide +kernel
private theorem row2221ok : ∀ s : OrbitMatrix.Shift, Good 2221 s := by decide +kernel
private theorem row2222ok : ∀ s : OrbitMatrix.Shift, Good 2222 s := by decide +kernel
private theorem row2223ok : ∀ s : OrbitMatrix.Shift, Good 2223 s := by decide +kernel
theorem check2208 : ∀ i, 2208 ≤ i → i < 2224 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2208ok) (singleton row2209ok)) (joinRanges (singleton row2210ok) (singleton row2211ok))) (joinRanges (joinRanges (singleton row2212ok) (singleton row2213ok)) (joinRanges (singleton row2214ok) (singleton row2215ok)))) (joinRanges (joinRanges (joinRanges (singleton row2216ok) (singleton row2217ok)) (joinRanges (singleton row2218ok) (singleton row2219ok))) (joinRanges (joinRanges (singleton row2220ok) (singleton row2221ok)) (joinRanges (singleton row2222ok) (singleton row2223ok)))))
end Folkman.Solution.RoundTwo.Record
