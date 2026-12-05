import Folkman.Record.Evidence.EvidenceCoverPart048
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block26624 : ∀ i : Fin 512, ok (i+26624) = true := by decide +kernel
private theorem piece26624 (i : Nat) (lo : 26624≤i) (hi : i<27136) : ok i = true := by
  have t := block26624 ⟨i-26624,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block27136 : ∀ i : Fin 512, ok (i+27136) = true := by decide +kernel
private theorem piece27136 (i : Nat) (lo : 27136≤i) (hi : i<27648) : ok i = true := by
  have t := block27136 ⟨i-27136,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block27648 : ∀ i : Fin 512, ok (i+27648) = true := by decide +kernel
private theorem piece27648 (i : Nat) (lo : 27648≤i) (hi : i<28160) : ok i = true := by
  have t := block27648 ⟨i-27648,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block28160 : ∀ i : Fin 512, ok (i+28160) = true := by decide +kernel
private theorem piece28160 (i : Nat) (lo : 28160≤i) (hi : i<28672) : ok i = true := by
  have t := block28160 ⟨i-28160,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart052 (i : Nat) (lo : 26624≤i) (hi : i<28672) : (found i) = true := (joinRanges (joinRanges piece26624 piece27136) (joinRanges piece27648 piece28160)) i lo hi
end Folkman.Solution.RoundTwo.Record
