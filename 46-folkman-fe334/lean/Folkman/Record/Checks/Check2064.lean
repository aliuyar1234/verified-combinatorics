import Folkman.Record.Checks.Check1968
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2064ok : ∀ s : OrbitMatrix.Shift, Good 2064 s := by decide +kernel
private theorem row2065ok : ∀ s : OrbitMatrix.Shift, Good 2065 s := by decide +kernel
private theorem row2066ok : ∀ s : OrbitMatrix.Shift, Good 2066 s := by decide +kernel
private theorem row2067ok : ∀ s : OrbitMatrix.Shift, Good 2067 s := by decide +kernel
private theorem row2068ok : ∀ s : OrbitMatrix.Shift, Good 2068 s := by decide +kernel
private theorem row2069ok : ∀ s : OrbitMatrix.Shift, Good 2069 s := by decide +kernel
private theorem row2070ok : ∀ s : OrbitMatrix.Shift, Good 2070 s := by decide +kernel
private theorem row2071ok : ∀ s : OrbitMatrix.Shift, Good 2071 s := by decide +kernel
private theorem row2072ok : ∀ s : OrbitMatrix.Shift, Good 2072 s := by decide +kernel
private theorem row2073ok : ∀ s : OrbitMatrix.Shift, Good 2073 s := by decide +kernel
private theorem row2074ok : ∀ s : OrbitMatrix.Shift, Good 2074 s := by decide +kernel
private theorem row2075ok : ∀ s : OrbitMatrix.Shift, Good 2075 s := by decide +kernel
private theorem row2076ok : ∀ s : OrbitMatrix.Shift, Good 2076 s := by decide +kernel
private theorem row2077ok : ∀ s : OrbitMatrix.Shift, Good 2077 s := by decide +kernel
private theorem row2078ok : ∀ s : OrbitMatrix.Shift, Good 2078 s := by decide +kernel
private theorem row2079ok : ∀ s : OrbitMatrix.Shift, Good 2079 s := by decide +kernel
theorem check2064 : ∀ i, 2064 ≤ i → i < 2080 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2064ok) (singleton row2065ok)) (joinRanges (singleton row2066ok) (singleton row2067ok))) (joinRanges (joinRanges (singleton row2068ok) (singleton row2069ok)) (joinRanges (singleton row2070ok) (singleton row2071ok)))) (joinRanges (joinRanges (joinRanges (singleton row2072ok) (singleton row2073ok)) (joinRanges (singleton row2074ok) (singleton row2075ok))) (joinRanges (joinRanges (singleton row2076ok) (singleton row2077ok)) (joinRanges (singleton row2078ok) (singleton row2079ok)))))
end Folkman.Solution.RoundTwo.Record
