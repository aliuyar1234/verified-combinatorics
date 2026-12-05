import Folkman.Record.Evidence.EvidenceTrianglePart016
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block5120 : ∀ i : Fin 256, ok (i+5120) = true := by decide +kernel
private theorem piece5120 (i : Nat) (lo : 5120≤i) (hi : i<5376) : ok i = true := by
  have t := block5120 ⟨i-5120,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block5376 : ∀ i : Fin 256, ok (i+5376) = true := by decide +kernel
private theorem piece5376 (i : Nat) (lo : 5376≤i) (hi : i<5632) : ok i = true := by
  have t := block5376 ⟨i-5376,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block5632 : ∀ i : Fin 256, ok (i+5632) = true := by decide +kernel
private theorem piece5632 (i : Nat) (lo : 5632≤i) (hi : i<5888) : ok i = true := by
  have t := block5632 ⟨i-5632,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block5888 : ∀ i : Fin 256, ok (i+5888) = true := by decide +kernel
private theorem piece5888 (i : Nat) (lo : 5888≤i) (hi : i<6144) : ok i = true := by
  have t := block5888 ⟨i-5888,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart020 (i : Nat) (lo : 5120≤i) (hi : i<6144) : (triTest i) = true := (joinRanges (joinRanges piece5120 piece5376) (joinRanges piece5632 piece5888)) i lo hi
end Folkman.Solution.RoundTwo.Record
