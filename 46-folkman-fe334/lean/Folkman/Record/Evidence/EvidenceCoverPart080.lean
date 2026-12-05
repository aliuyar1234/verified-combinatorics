import Folkman.Record.Evidence.EvidenceCoverPart076
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block40960 : ∀ i : Fin 512, ok (i+40960) = true := by decide +kernel
private theorem piece40960 (i : Nat) (lo : 40960≤i) (hi : i<41472) : ok i = true := by
  have t := block40960 ⟨i-40960,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block41472 : ∀ i : Fin 512, ok (i+41472) = true := by decide +kernel
private theorem piece41472 (i : Nat) (lo : 41472≤i) (hi : i<41984) : ok i = true := by
  have t := block41472 ⟨i-41472,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block41984 : ∀ i : Fin 512, ok (i+41984) = true := by decide +kernel
private theorem piece41984 (i : Nat) (lo : 41984≤i) (hi : i<42496) : ok i = true := by
  have t := block41984 ⟨i-41984,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block42496 : ∀ i : Fin 512, ok (i+42496) = true := by decide +kernel
private theorem piece42496 (i : Nat) (lo : 42496≤i) (hi : i<43008) : ok i = true := by
  have t := block42496 ⟨i-42496,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart080 (i : Nat) (lo : 40960≤i) (hi : i<43008) : (found i) = true := (joinRanges (joinRanges piece40960 piece41472) (joinRanges piece41984 piece42496)) i lo hi
end Folkman.Solution.RoundTwo.Record
