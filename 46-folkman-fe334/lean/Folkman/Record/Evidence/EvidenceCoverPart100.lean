import Folkman.Record.Evidence.EvidenceCoverPart096
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block51200 : ∀ i : Fin 512, ok (i+51200) = true := by decide +kernel
private theorem piece51200 (i : Nat) (lo : 51200≤i) (hi : i<51712) : ok i = true := by
  have t := block51200 ⟨i-51200,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block51712 : ∀ i : Fin 512, ok (i+51712) = true := by decide +kernel
private theorem piece51712 (i : Nat) (lo : 51712≤i) (hi : i<52224) : ok i = true := by
  have t := block51712 ⟨i-51712,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block52224 : ∀ i : Fin 512, ok (i+52224) = true := by decide +kernel
private theorem piece52224 (i : Nat) (lo : 52224≤i) (hi : i<52736) : ok i = true := by
  have t := block52224 ⟨i-52224,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block52736 : ∀ i : Fin 512, ok (i+52736) = true := by decide +kernel
private theorem piece52736 (i : Nat) (lo : 52736≤i) (hi : i<53248) : ok i = true := by
  have t := block52736 ⟨i-52736,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart100 (i : Nat) (lo : 51200≤i) (hi : i<53248) : (found i) = true := (joinRanges (joinRanges piece51200 piece51712) (joinRanges piece52224 piece52736)) i lo hi
end Folkman.Solution.RoundTwo.Record
