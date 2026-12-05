import Folkman.Record.Evidence.EvidenceCoverPart044
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block24576 : ∀ i : Fin 512, ok (i+24576) = true := by decide +kernel
private theorem piece24576 (i : Nat) (lo : 24576≤i) (hi : i<25088) : ok i = true := by
  have t := block24576 ⟨i-24576,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block25088 : ∀ i : Fin 512, ok (i+25088) = true := by decide +kernel
private theorem piece25088 (i : Nat) (lo : 25088≤i) (hi : i<25600) : ok i = true := by
  have t := block25088 ⟨i-25088,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block25600 : ∀ i : Fin 512, ok (i+25600) = true := by decide +kernel
private theorem piece25600 (i : Nat) (lo : 25600≤i) (hi : i<26112) : ok i = true := by
  have t := block25600 ⟨i-25600,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block26112 : ∀ i : Fin 512, ok (i+26112) = true := by decide +kernel
private theorem piece26112 (i : Nat) (lo : 26112≤i) (hi : i<26624) : ok i = true := by
  have t := block26112 ⟨i-26112,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart048 (i : Nat) (lo : 24576≤i) (hi : i<26624) : (found i) = true := (joinRanges (joinRanges piece24576 piece25088) (joinRanges piece25600 piece26112)) i lo hi
end Folkman.Solution.RoundTwo.Record
