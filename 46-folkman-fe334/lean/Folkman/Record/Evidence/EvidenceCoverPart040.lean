import Folkman.Record.Evidence.EvidenceCoverPart036
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block20480 : ∀ i : Fin 512, ok (i+20480) = true := by decide +kernel
private theorem piece20480 (i : Nat) (lo : 20480≤i) (hi : i<20992) : ok i = true := by
  have t := block20480 ⟨i-20480,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block20992 : ∀ i : Fin 512, ok (i+20992) = true := by decide +kernel
private theorem piece20992 (i : Nat) (lo : 20992≤i) (hi : i<21504) : ok i = true := by
  have t := block20992 ⟨i-20992,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block21504 : ∀ i : Fin 512, ok (i+21504) = true := by decide +kernel
private theorem piece21504 (i : Nat) (lo : 21504≤i) (hi : i<22016) : ok i = true := by
  have t := block21504 ⟨i-21504,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block22016 : ∀ i : Fin 512, ok (i+22016) = true := by decide +kernel
private theorem piece22016 (i : Nat) (lo : 22016≤i) (hi : i<22528) : ok i = true := by
  have t := block22016 ⟨i-22016,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart040 (i : Nat) (lo : 20480≤i) (hi : i<22528) : (found i) = true := (joinRanges (joinRanges piece20480 piece20992) (joinRanges piece21504 piece22016)) i lo hi
end Folkman.Solution.RoundTwo.Record
