import Folkman.Record.Evidence.EvidenceTrianglePart048
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block13312 : ∀ i : Fin 256, ok (i+13312) = true := by decide +kernel
private theorem piece13312 (i : Nat) (lo : 13312≤i) (hi : i<13568) : ok i = true := by
  have t := block13312 ⟨i-13312,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block13568 : ∀ i : Fin 256, ok (i+13568) = true := by decide +kernel
private theorem piece13568 (i : Nat) (lo : 13568≤i) (hi : i<13824) : ok i = true := by
  have t := block13568 ⟨i-13568,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block13824 : ∀ i : Fin 256, ok (i+13824) = true := by decide +kernel
private theorem piece13824 (i : Nat) (lo : 13824≤i) (hi : i<14080) : ok i = true := by
  have t := block13824 ⟨i-13824,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block14080 : ∀ i : Fin 256, ok (i+14080) = true := by decide +kernel
private theorem piece14080 (i : Nat) (lo : 14080≤i) (hi : i<14336) : ok i = true := by
  have t := block14080 ⟨i-14080,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart052 (i : Nat) (lo : 13312≤i) (hi : i<14336) : (triTest i) = true := (joinRanges (joinRanges piece13312 piece13568) (joinRanges piece13824 piece14080)) i lo hi
end Folkman.Solution.RoundTwo.Record
