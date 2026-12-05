import Folkman.Record.Evidence.EvidenceCoverPart100
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block53248 : ∀ i : Fin 512, ok (i+53248) = true := by decide +kernel
private theorem piece53248 (i : Nat) (lo : 53248≤i) (hi : i<53760) : ok i = true := by
  have t := block53248 ⟨i-53248,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block53760 : ∀ i : Fin 512, ok (i+53760) = true := by decide +kernel
private theorem piece53760 (i : Nat) (lo : 53760≤i) (hi : i<54272) : ok i = true := by
  have t := block53760 ⟨i-53760,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block54272 : ∀ i : Fin 512, ok (i+54272) = true := by decide +kernel
private theorem piece54272 (i : Nat) (lo : 54272≤i) (hi : i<54784) : ok i = true := by
  have t := block54272 ⟨i-54272,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block54784 : ∀ i : Fin 512, ok (i+54784) = true := by decide +kernel
private theorem piece54784 (i : Nat) (lo : 54784≤i) (hi : i<55296) : ok i = true := by
  have t := block54784 ⟨i-54784,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart104 (i : Nat) (lo : 53248≤i) (hi : i<55296) : (found i) = true := (joinRanges (joinRanges piece53248 piece53760) (joinRanges piece54272 piece54784)) i lo hi
end Folkman.Solution.RoundTwo.Record
