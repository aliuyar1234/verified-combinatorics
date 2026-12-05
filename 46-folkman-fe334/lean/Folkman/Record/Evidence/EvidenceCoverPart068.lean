import Folkman.Record.Evidence.EvidenceCoverPart064
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block34816 : ∀ i : Fin 512, ok (i+34816) = true := by decide +kernel
private theorem piece34816 (i : Nat) (lo : 34816≤i) (hi : i<35328) : ok i = true := by
  have t := block34816 ⟨i-34816,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block35328 : ∀ i : Fin 512, ok (i+35328) = true := by decide +kernel
private theorem piece35328 (i : Nat) (lo : 35328≤i) (hi : i<35840) : ok i = true := by
  have t := block35328 ⟨i-35328,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block35840 : ∀ i : Fin 512, ok (i+35840) = true := by decide +kernel
private theorem piece35840 (i : Nat) (lo : 35840≤i) (hi : i<36352) : ok i = true := by
  have t := block35840 ⟨i-35840,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block36352 : ∀ i : Fin 512, ok (i+36352) = true := by decide +kernel
private theorem piece36352 (i : Nat) (lo : 36352≤i) (hi : i<36864) : ok i = true := by
  have t := block36352 ⟨i-36352,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart068 (i : Nat) (lo : 34816≤i) (hi : i<36864) : (found i) = true := (joinRanges (joinRanges piece34816 piece35328) (joinRanges piece35840 piece36352)) i lo hi
end Folkman.Solution.RoundTwo.Record
