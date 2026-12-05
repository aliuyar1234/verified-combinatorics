import Folkman.Record.Checks.Check0896
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row992ok : ∀ s : OrbitMatrix.Shift, Good 992 s := by decide +kernel
private theorem row993ok : ∀ s : OrbitMatrix.Shift, Good 993 s := by decide +kernel
private theorem row994ok : ∀ s : OrbitMatrix.Shift, Good 994 s := by decide +kernel
private theorem row995ok : ∀ s : OrbitMatrix.Shift, Good 995 s := by decide +kernel
private theorem row996ok : ∀ s : OrbitMatrix.Shift, Good 996 s := by decide +kernel
private theorem row997ok : ∀ s : OrbitMatrix.Shift, Good 997 s := by decide +kernel
private theorem row998ok : ∀ s : OrbitMatrix.Shift, Good 998 s := by decide +kernel
private theorem row999ok : ∀ s : OrbitMatrix.Shift, Good 999 s := by decide +kernel
private theorem row1000ok : ∀ s : OrbitMatrix.Shift, Good 1000 s := by decide +kernel
private theorem row1001ok : ∀ s : OrbitMatrix.Shift, Good 1001 s := by decide +kernel
private theorem row1002ok : ∀ s : OrbitMatrix.Shift, Good 1002 s := by decide +kernel
private theorem row1003ok : ∀ s : OrbitMatrix.Shift, Good 1003 s := by decide +kernel
private theorem row1004ok : ∀ s : OrbitMatrix.Shift, Good 1004 s := by decide +kernel
private theorem row1005ok : ∀ s : OrbitMatrix.Shift, Good 1005 s := by decide +kernel
private theorem row1006ok : ∀ s : OrbitMatrix.Shift, Good 1006 s := by decide +kernel
private theorem row1007ok : ∀ s : OrbitMatrix.Shift, Good 1007 s := by decide +kernel
theorem check992 : ∀ i, 992 ≤ i → i < 1008 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row992ok) (singleton row993ok)) (joinRanges (singleton row994ok) (singleton row995ok))) (joinRanges (joinRanges (singleton row996ok) (singleton row997ok)) (joinRanges (singleton row998ok) (singleton row999ok)))) (joinRanges (joinRanges (joinRanges (singleton row1000ok) (singleton row1001ok)) (joinRanges (singleton row1002ok) (singleton row1003ok))) (joinRanges (joinRanges (singleton row1004ok) (singleton row1005ok)) (joinRanges (singleton row1006ok) (singleton row1007ok)))))
end Folkman.Solution.RoundTwo.Record
