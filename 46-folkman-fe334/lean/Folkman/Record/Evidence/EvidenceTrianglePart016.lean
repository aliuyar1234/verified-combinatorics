import Folkman.Record.Evidence.EvidenceTrianglePart012
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block4096 : ∀ i : Fin 256, ok (i+4096) = true := by decide +kernel
private theorem piece4096 (i : Nat) (lo : 4096≤i) (hi : i<4352) : ok i = true := by
  have t := block4096 ⟨i-4096,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block4352 : ∀ i : Fin 256, ok (i+4352) = true := by decide +kernel
private theorem piece4352 (i : Nat) (lo : 4352≤i) (hi : i<4608) : ok i = true := by
  have t := block4352 ⟨i-4352,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block4608 : ∀ i : Fin 256, ok (i+4608) = true := by decide +kernel
private theorem piece4608 (i : Nat) (lo : 4608≤i) (hi : i<4864) : ok i = true := by
  have t := block4608 ⟨i-4608,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block4864 : ∀ i : Fin 256, ok (i+4864) = true := by decide +kernel
private theorem piece4864 (i : Nat) (lo : 4864≤i) (hi : i<5120) : ok i = true := by
  have t := block4864 ⟨i-4864,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart016 (i : Nat) (lo : 4096≤i) (hi : i<5120) : (triTest i) = true := (joinRanges (joinRanges piece4096 piece4352) (joinRanges piece4608 piece4864)) i lo hi
end Folkman.Solution.RoundTwo.Record
