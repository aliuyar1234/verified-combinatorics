import Folkman.Record.Evidence.EvidenceTrianglePart008
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block3072 : ∀ i : Fin 256, ok (i+3072) = true := by decide +kernel
private theorem piece3072 (i : Nat) (lo : 3072≤i) (hi : i<3328) : ok i = true := by
  have t := block3072 ⟨i-3072,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3328 : ∀ i : Fin 256, ok (i+3328) = true := by decide +kernel
private theorem piece3328 (i : Nat) (lo : 3328≤i) (hi : i<3584) : ok i = true := by
  have t := block3328 ⟨i-3328,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3584 : ∀ i : Fin 256, ok (i+3584) = true := by decide +kernel
private theorem piece3584 (i : Nat) (lo : 3584≤i) (hi : i<3840) : ok i = true := by
  have t := block3584 ⟨i-3584,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3840 : ∀ i : Fin 256, ok (i+3840) = true := by decide +kernel
private theorem piece3840 (i : Nat) (lo : 3840≤i) (hi : i<4096) : ok i = true := by
  have t := block3840 ⟨i-3840,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart012 (i : Nat) (lo : 3072≤i) (hi : i<4096) : (triTest i) = true := (joinRanges (joinRanges piece3072 piece3328) (joinRanges piece3584 piece3840)) i lo hi
end Folkman.Solution.RoundTwo.Record
