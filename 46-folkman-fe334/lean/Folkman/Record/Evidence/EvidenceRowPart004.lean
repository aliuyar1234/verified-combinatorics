import Folkman.Record.Evidence.EvidenceRowPart000
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block512 : ∀ i : Fin 128, ok (i+512) = true := by decide +kernel
private theorem piece512 (i : Nat) (lo : 512≤i) (hi : i<640) : ok i = true := by
  have t := block512 ⟨i-512,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block640 : ∀ i : Fin 128, ok (i+640) = true := by decide +kernel
private theorem piece640 (i : Nat) (lo : 640≤i) (hi : i<768) : ok i = true := by
  have t := block640 ⟨i-640,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block768 : ∀ i : Fin 128, ok (i+768) = true := by decide +kernel
private theorem piece768 (i : Nat) (lo : 768≤i) (hi : i<896) : ok i = true := by
  have t := block768 ⟨i-768,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block896 : ∀ i : Fin 128, ok (i+896) = true := by decide +kernel
private theorem piece896 (i : Nat) (lo : 896≤i) (hi : i<1024) : ok i = true := by
  have t := block896 ⟨i-896,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart004 (i : Nat) (lo : 512≤i) (hi : i<1024) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece512 piece640) (joinRanges piece768 piece896)) i lo hi
end Folkman.Solution.RoundTwo.Record
