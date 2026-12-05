import Folkman.Record.Evidence.EvidenceCoverPart040
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block22528 : ∀ i : Fin 512, ok (i+22528) = true := by decide +kernel
private theorem piece22528 (i : Nat) (lo : 22528≤i) (hi : i<23040) : ok i = true := by
  have t := block22528 ⟨i-22528,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block23040 : ∀ i : Fin 512, ok (i+23040) = true := by decide +kernel
private theorem piece23040 (i : Nat) (lo : 23040≤i) (hi : i<23552) : ok i = true := by
  have t := block23040 ⟨i-23040,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block23552 : ∀ i : Fin 512, ok (i+23552) = true := by decide +kernel
private theorem piece23552 (i : Nat) (lo : 23552≤i) (hi : i<24064) : ok i = true := by
  have t := block23552 ⟨i-23552,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block24064 : ∀ i : Fin 512, ok (i+24064) = true := by decide +kernel
private theorem piece24064 (i : Nat) (lo : 24064≤i) (hi : i<24576) : ok i = true := by
  have t := block24064 ⟨i-24064,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart044 (i : Nat) (lo : 22528≤i) (hi : i<24576) : (found i) = true := (joinRanges (joinRanges piece22528 piece23040) (joinRanges piece23552 piece24064)) i lo hi
end Folkman.Solution.RoundTwo.Record
