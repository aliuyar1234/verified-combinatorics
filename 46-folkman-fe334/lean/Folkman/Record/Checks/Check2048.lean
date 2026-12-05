import Folkman.Record.Checks.Check1952
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2048ok : ∀ s : OrbitMatrix.Shift, Good 2048 s := by decide +kernel
private theorem row2049ok : ∀ s : OrbitMatrix.Shift, Good 2049 s := by decide +kernel
private theorem row2050ok : ∀ s : OrbitMatrix.Shift, Good 2050 s := by decide +kernel
private theorem row2051ok : ∀ s : OrbitMatrix.Shift, Good 2051 s := by decide +kernel
private theorem row2052ok : ∀ s : OrbitMatrix.Shift, Good 2052 s := by decide +kernel
private theorem row2053ok : ∀ s : OrbitMatrix.Shift, Good 2053 s := by decide +kernel
private theorem row2054ok : ∀ s : OrbitMatrix.Shift, Good 2054 s := by decide +kernel
private theorem row2055ok : ∀ s : OrbitMatrix.Shift, Good 2055 s := by decide +kernel
private theorem row2056ok : ∀ s : OrbitMatrix.Shift, Good 2056 s := by decide +kernel
private theorem row2057ok : ∀ s : OrbitMatrix.Shift, Good 2057 s := by decide +kernel
private theorem row2058ok : ∀ s : OrbitMatrix.Shift, Good 2058 s := by decide +kernel
private theorem row2059ok : ∀ s : OrbitMatrix.Shift, Good 2059 s := by decide +kernel
private theorem row2060ok : ∀ s : OrbitMatrix.Shift, Good 2060 s := by decide +kernel
private theorem row2061ok : ∀ s : OrbitMatrix.Shift, Good 2061 s := by decide +kernel
private theorem row2062ok : ∀ s : OrbitMatrix.Shift, Good 2062 s := by decide +kernel
private theorem row2063ok : ∀ s : OrbitMatrix.Shift, Good 2063 s := by decide +kernel
theorem check2048 : ∀ i, 2048 ≤ i → i < 2064 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2048ok) (singleton row2049ok)) (joinRanges (singleton row2050ok) (singleton row2051ok))) (joinRanges (joinRanges (singleton row2052ok) (singleton row2053ok)) (joinRanges (singleton row2054ok) (singleton row2055ok)))) (joinRanges (joinRanges (joinRanges (singleton row2056ok) (singleton row2057ok)) (joinRanges (singleton row2058ok) (singleton row2059ok))) (joinRanges (joinRanges (singleton row2060ok) (singleton row2061ok)) (joinRanges (singleton row2062ok) (singleton row2063ok)))))
end Folkman.Solution.RoundTwo.Record
