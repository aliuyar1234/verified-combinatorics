import Folkman.Record.Checks.Check2016
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2112ok : ∀ s : OrbitMatrix.Shift, Good 2112 s := by decide +kernel
private theorem row2113ok : ∀ s : OrbitMatrix.Shift, Good 2113 s := by decide +kernel
private theorem row2114ok : ∀ s : OrbitMatrix.Shift, Good 2114 s := by decide +kernel
private theorem row2115ok : ∀ s : OrbitMatrix.Shift, Good 2115 s := by decide +kernel
private theorem row2116ok : ∀ s : OrbitMatrix.Shift, Good 2116 s := by decide +kernel
private theorem row2117ok : ∀ s : OrbitMatrix.Shift, Good 2117 s := by decide +kernel
private theorem row2118ok : ∀ s : OrbitMatrix.Shift, Good 2118 s := by decide +kernel
private theorem row2119ok : ∀ s : OrbitMatrix.Shift, Good 2119 s := by decide +kernel
private theorem row2120ok : ∀ s : OrbitMatrix.Shift, Good 2120 s := by decide +kernel
private theorem row2121ok : ∀ s : OrbitMatrix.Shift, Good 2121 s := by decide +kernel
private theorem row2122ok : ∀ s : OrbitMatrix.Shift, Good 2122 s := by decide +kernel
private theorem row2123ok : ∀ s : OrbitMatrix.Shift, Good 2123 s := by decide +kernel
private theorem row2124ok : ∀ s : OrbitMatrix.Shift, Good 2124 s := by decide +kernel
private theorem row2125ok : ∀ s : OrbitMatrix.Shift, Good 2125 s := by decide +kernel
private theorem row2126ok : ∀ s : OrbitMatrix.Shift, Good 2126 s := by decide +kernel
private theorem row2127ok : ∀ s : OrbitMatrix.Shift, Good 2127 s := by decide +kernel
theorem check2112 : ∀ i, 2112 ≤ i → i < 2128 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2112ok) (singleton row2113ok)) (joinRanges (singleton row2114ok) (singleton row2115ok))) (joinRanges (joinRanges (singleton row2116ok) (singleton row2117ok)) (joinRanges (singleton row2118ok) (singleton row2119ok)))) (joinRanges (joinRanges (joinRanges (singleton row2120ok) (singleton row2121ok)) (joinRanges (singleton row2122ok) (singleton row2123ok))) (joinRanges (joinRanges (singleton row2124ok) (singleton row2125ok)) (joinRanges (singleton row2126ok) (singleton row2127ok)))))
end Folkman.Solution.RoundTwo.Record
