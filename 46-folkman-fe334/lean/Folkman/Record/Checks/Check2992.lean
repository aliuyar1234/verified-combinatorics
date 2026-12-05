import Folkman.Record.Checks.Check2896
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2992ok : ∀ s : OrbitMatrix.Shift, Good 2992 s := by decide +kernel
private theorem row2993ok : ∀ s : OrbitMatrix.Shift, Good 2993 s := by decide +kernel
private theorem row2994ok : ∀ s : OrbitMatrix.Shift, Good 2994 s := by decide +kernel
private theorem row2995ok : ∀ s : OrbitMatrix.Shift, Good 2995 s := by decide +kernel
private theorem row2996ok : ∀ s : OrbitMatrix.Shift, Good 2996 s := by decide +kernel
private theorem row2997ok : ∀ s : OrbitMatrix.Shift, Good 2997 s := by decide +kernel
private theorem row2998ok : ∀ s : OrbitMatrix.Shift, Good 2998 s := by decide +kernel
private theorem row2999ok : ∀ s : OrbitMatrix.Shift, Good 2999 s := by decide +kernel
private theorem row3000ok : ∀ s : OrbitMatrix.Shift, Good 3000 s := by decide +kernel
private theorem row3001ok : ∀ s : OrbitMatrix.Shift, Good 3001 s := by decide +kernel
private theorem row3002ok : ∀ s : OrbitMatrix.Shift, Good 3002 s := by decide +kernel
private theorem row3003ok : ∀ s : OrbitMatrix.Shift, Good 3003 s := by decide +kernel
private theorem row3004ok : ∀ s : OrbitMatrix.Shift, Good 3004 s := by decide +kernel
private theorem row3005ok : ∀ s : OrbitMatrix.Shift, Good 3005 s := by decide +kernel
private theorem row3006ok : ∀ s : OrbitMatrix.Shift, Good 3006 s := by decide +kernel
private theorem row3007ok : ∀ s : OrbitMatrix.Shift, Good 3007 s := by decide +kernel
theorem check2992 : ∀ i, 2992 ≤ i → i < 3008 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2992ok) (singleton row2993ok)) (joinRanges (singleton row2994ok) (singleton row2995ok))) (joinRanges (joinRanges (singleton row2996ok) (singleton row2997ok)) (joinRanges (singleton row2998ok) (singleton row2999ok)))) (joinRanges (joinRanges (joinRanges (singleton row3000ok) (singleton row3001ok)) (joinRanges (singleton row3002ok) (singleton row3003ok))) (joinRanges (joinRanges (singleton row3004ok) (singleton row3005ok)) (joinRanges (singleton row3006ok) (singleton row3007ok)))))
end Folkman.Solution.RoundTwo.Record
