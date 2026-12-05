import Folkman.Record.Evidence.EvidenceEdgePart004
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block512 : ∀ i : Fin 64, ok (i+512) = true := by decide +kernel
private theorem piece512 (i : Nat) (lo : 512≤i) (hi : i<576) : ok i = true := by
  have t := block512 ⟨i-512,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block576 : ∀ i : Fin 64, ok (i+576) = true := by decide +kernel
private theorem piece576 (i : Nat) (lo : 576≤i) (hi : i<640) : ok i = true := by
  have t := block576 ⟨i-576,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block640 : ∀ i : Fin 64, ok (i+640) = true := by decide +kernel
private theorem piece640 (i : Nat) (lo : 640≤i) (hi : i<704) : ok i = true := by
  have t := block640 ⟨i-640,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block704 : ∀ i : Fin 64, ok (i+704) = true := by decide +kernel
private theorem piece704 (i : Nat) (lo : 704≤i) (hi : i<768) : ok i = true := by
  have t := block704 ⟨i-704,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart008 (i : Nat) (lo : 512≤i) (hi : i<768) : (seedValid i) = true := (joinRanges (joinRanges piece512 piece576) (joinRanges piece640 piece704)) i lo hi
end Folkman.Solution.RoundTwo.Record
