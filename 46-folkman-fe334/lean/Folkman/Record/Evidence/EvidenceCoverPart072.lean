import Folkman.Record.Evidence.EvidenceCoverPart068
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block36864 : ∀ i : Fin 512, ok (i+36864) = true := by decide +kernel
private theorem piece36864 (i : Nat) (lo : 36864≤i) (hi : i<37376) : ok i = true := by
  have t := block36864 ⟨i-36864,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block37376 : ∀ i : Fin 512, ok (i+37376) = true := by decide +kernel
private theorem piece37376 (i : Nat) (lo : 37376≤i) (hi : i<37888) : ok i = true := by
  have t := block37376 ⟨i-37376,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block37888 : ∀ i : Fin 512, ok (i+37888) = true := by decide +kernel
private theorem piece37888 (i : Nat) (lo : 37888≤i) (hi : i<38400) : ok i = true := by
  have t := block37888 ⟨i-37888,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block38400 : ∀ i : Fin 512, ok (i+38400) = true := by decide +kernel
private theorem piece38400 (i : Nat) (lo : 38400≤i) (hi : i<38912) : ok i = true := by
  have t := block38400 ⟨i-38400,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart072 (i : Nat) (lo : 36864≤i) (hi : i<38912) : (found i) = true := (joinRanges (joinRanges piece36864 piece37376) (joinRanges piece37888 piece38400)) i lo hi
end Folkman.Solution.RoundTwo.Record
