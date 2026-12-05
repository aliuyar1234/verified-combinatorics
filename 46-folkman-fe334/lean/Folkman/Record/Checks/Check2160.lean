import Folkman.Record.Checks.Check2064
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2160ok : ∀ s : OrbitMatrix.Shift, Good 2160 s := by decide +kernel
private theorem row2161ok : ∀ s : OrbitMatrix.Shift, Good 2161 s := by decide +kernel
private theorem row2162ok : ∀ s : OrbitMatrix.Shift, Good 2162 s := by decide +kernel
private theorem row2163ok : ∀ s : OrbitMatrix.Shift, Good 2163 s := by decide +kernel
private theorem row2164ok : ∀ s : OrbitMatrix.Shift, Good 2164 s := by decide +kernel
private theorem row2165ok : ∀ s : OrbitMatrix.Shift, Good 2165 s := by decide +kernel
private theorem row2166ok : ∀ s : OrbitMatrix.Shift, Good 2166 s := by decide +kernel
private theorem row2167ok : ∀ s : OrbitMatrix.Shift, Good 2167 s := by decide +kernel
private theorem row2168ok : ∀ s : OrbitMatrix.Shift, Good 2168 s := by decide +kernel
private theorem row2169ok : ∀ s : OrbitMatrix.Shift, Good 2169 s := by decide +kernel
private theorem row2170ok : ∀ s : OrbitMatrix.Shift, Good 2170 s := by decide +kernel
private theorem row2171ok : ∀ s : OrbitMatrix.Shift, Good 2171 s := by decide +kernel
private theorem row2172ok : ∀ s : OrbitMatrix.Shift, Good 2172 s := by decide +kernel
private theorem row2173ok : ∀ s : OrbitMatrix.Shift, Good 2173 s := by decide +kernel
private theorem row2174ok : ∀ s : OrbitMatrix.Shift, Good 2174 s := by decide +kernel
private theorem row2175ok : ∀ s : OrbitMatrix.Shift, Good 2175 s := by decide +kernel
theorem check2160 : ∀ i, 2160 ≤ i → i < 2176 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2160ok) (singleton row2161ok)) (joinRanges (singleton row2162ok) (singleton row2163ok))) (joinRanges (joinRanges (singleton row2164ok) (singleton row2165ok)) (joinRanges (singleton row2166ok) (singleton row2167ok)))) (joinRanges (joinRanges (joinRanges (singleton row2168ok) (singleton row2169ok)) (joinRanges (singleton row2170ok) (singleton row2171ok))) (joinRanges (joinRanges (singleton row2172ok) (singleton row2173ok)) (joinRanges (singleton row2174ok) (singleton row2175ok)))))
end Folkman.Solution.RoundTwo.Record
