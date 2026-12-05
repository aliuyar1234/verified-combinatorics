import Folkman.Record.Evidence.EvidenceEdgePart012
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block1024 : ∀ i : Fin 64, ok (i+1024) = true := by decide +kernel
private theorem piece1024 (i : Nat) (lo : 1024≤i) (hi : i<1088) : ok i = true := by
  have t := block1024 ⟨i-1024,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1088 : ∀ i : Fin 64, ok (i+1088) = true := by decide +kernel
private theorem piece1088 (i : Nat) (lo : 1088≤i) (hi : i<1152) : ok i = true := by
  have t := block1088 ⟨i-1088,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1152 : ∀ i : Fin 64, ok (i+1152) = true := by decide +kernel
private theorem piece1152 (i : Nat) (lo : 1152≤i) (hi : i<1216) : ok i = true := by
  have t := block1152 ⟨i-1152,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1216 : ∀ i : Fin 64, ok (i+1216) = true := by decide +kernel
private theorem piece1216 (i : Nat) (lo : 1216≤i) (hi : i<1280) : ok i = true := by
  have t := block1216 ⟨i-1216,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart016 (i : Nat) (lo : 1024≤i) (hi : i<1280) : (seedValid i) = true := (joinRanges (joinRanges piece1024 piece1088) (joinRanges piece1152 piece1216)) i lo hi
end Folkman.Solution.RoundTwo.Record
