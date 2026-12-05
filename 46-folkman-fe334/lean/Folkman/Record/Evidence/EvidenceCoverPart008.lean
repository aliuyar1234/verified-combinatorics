import Folkman.Record.Evidence.EvidenceCoverPart004
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block4096 : ∀ i : Fin 512, ok (i+4096) = true := by decide +kernel
private theorem piece4096 (i : Nat) (lo : 4096≤i) (hi : i<4608) : ok i = true := by
  have t := block4096 ⟨i-4096,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block4608 : ∀ i : Fin 512, ok (i+4608) = true := by decide +kernel
private theorem piece4608 (i : Nat) (lo : 4608≤i) (hi : i<5120) : ok i = true := by
  have t := block4608 ⟨i-4608,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block5120 : ∀ i : Fin 512, ok (i+5120) = true := by decide +kernel
private theorem piece5120 (i : Nat) (lo : 5120≤i) (hi : i<5632) : ok i = true := by
  have t := block5120 ⟨i-5120,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block5632 : ∀ i : Fin 512, ok (i+5632) = true := by decide +kernel
private theorem piece5632 (i : Nat) (lo : 5632≤i) (hi : i<6144) : ok i = true := by
  have t := block5632 ⟨i-5632,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart008 (i : Nat) (lo : 4096≤i) (hi : i<6144) : (found i) = true := (joinRanges (joinRanges piece4096 piece4608) (joinRanges piece5120 piece5632)) i lo hi
end Folkman.Solution.RoundTwo.Record
