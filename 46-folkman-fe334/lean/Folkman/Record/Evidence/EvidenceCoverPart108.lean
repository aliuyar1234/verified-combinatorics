import Folkman.Record.Evidence.EvidenceCoverPart104
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block55296 : ∀ i : Fin 512, ok (i+55296) = true := by decide +kernel
private theorem piece55296 (i : Nat) (lo : 55296≤i) (hi : i<55808) : ok i = true := by
  have t := block55296 ⟨i-55296,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block55808 : ∀ i : Fin 512, ok (i+55808) = true := by decide +kernel
private theorem piece55808 (i : Nat) (lo : 55808≤i) (hi : i<56320) : ok i = true := by
  have t := block55808 ⟨i-55808,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block56320 : ∀ i : Fin 47, ok (i+56320) = true := by decide +kernel
private theorem piece56320 (i : Nat) (lo : 56320≤i) (hi : i<56367) : ok i = true := by
  have t := block56320 ⟨i-56320,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart108 (i : Nat) (lo : 55296≤i) (hi : i<56367) : (found i) = true := (joinRanges piece55296 (joinRanges piece55808 piece56320)) i lo hi
end Folkman.Solution.RoundTwo.Record
