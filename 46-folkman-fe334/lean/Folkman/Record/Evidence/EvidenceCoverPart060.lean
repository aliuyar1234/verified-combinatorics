import Folkman.Record.Evidence.EvidenceCoverPart056
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block30720 : ∀ i : Fin 512, ok (i+30720) = true := by decide +kernel
private theorem piece30720 (i : Nat) (lo : 30720≤i) (hi : i<31232) : ok i = true := by
  have t := block30720 ⟨i-30720,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block31232 : ∀ i : Fin 512, ok (i+31232) = true := by decide +kernel
private theorem piece31232 (i : Nat) (lo : 31232≤i) (hi : i<31744) : ok i = true := by
  have t := block31232 ⟨i-31232,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block31744 : ∀ i : Fin 512, ok (i+31744) = true := by decide +kernel
private theorem piece31744 (i : Nat) (lo : 31744≤i) (hi : i<32256) : ok i = true := by
  have t := block31744 ⟨i-31744,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block32256 : ∀ i : Fin 512, ok (i+32256) = true := by decide +kernel
private theorem piece32256 (i : Nat) (lo : 32256≤i) (hi : i<32768) : ok i = true := by
  have t := block32256 ⟨i-32256,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart060 (i : Nat) (lo : 30720≤i) (hi : i<32768) : (found i) = true := (joinRanges (joinRanges piece30720 piece31232) (joinRanges piece31744 piece32256)) i lo hi
end Folkman.Solution.RoundTwo.Record
