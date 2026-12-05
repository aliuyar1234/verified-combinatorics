import Folkman.Record.Ranges
import Folkman.Record.Factors
import Folkman.Record.RecordInput
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix PackedPositive Gram

def Good (i : Nat) (s : Shift) : Prop :=
  factorOK width n bias (if s=0 then scale else 0) i (raw s i) = true ∧
  checkedProduct width n i (packedProduct rows 49 raw (sums (cls i)) i s) eps (pivot i s) = true
noncomputable instance (i : Nat) (s : Shift) : Decidable (Good i s) := inferInstanceAs (Decidable (_ ∧ _))

end Folkman.Solution.RoundTwo.Record
