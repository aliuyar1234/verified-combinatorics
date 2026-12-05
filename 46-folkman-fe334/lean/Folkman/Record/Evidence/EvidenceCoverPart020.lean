import Folkman.Record.Evidence.EvidenceCoverPart016
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block10240 : ∀ i : Fin 512, ok (i+10240) = true := by decide +kernel
private theorem piece10240 (i : Nat) (lo : 10240≤i) (hi : i<10752) : ok i = true := by
  have t := block10240 ⟨i-10240,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block10752 : ∀ i : Fin 512, ok (i+10752) = true := by decide +kernel
private theorem piece10752 (i : Nat) (lo : 10752≤i) (hi : i<11264) : ok i = true := by
  have t := block10752 ⟨i-10752,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block11264 : ∀ i : Fin 512, ok (i+11264) = true := by decide +kernel
private theorem piece11264 (i : Nat) (lo : 11264≤i) (hi : i<11776) : ok i = true := by
  have t := block11264 ⟨i-11264,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block11776 : ∀ i : Fin 512, ok (i+11776) = true := by decide +kernel
private theorem piece11776 (i : Nat) (lo : 11776≤i) (hi : i<12288) : ok i = true := by
  have t := block11776 ⟨i-11776,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart020 (i : Nat) (lo : 10240≤i) (hi : i<12288) : (found i) = true := (joinRanges (joinRanges piece10240 piece10752) (joinRanges piece11264 piece11776)) i lo hi
end Folkman.Solution.RoundTwo.Record
