import Folkman.Record.Evidence.EvidenceTrianglePart044
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block12288 : ∀ i : Fin 256, ok (i+12288) = true := by decide +kernel
private theorem piece12288 (i : Nat) (lo : 12288≤i) (hi : i<12544) : ok i = true := by
  have t := block12288 ⟨i-12288,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block12544 : ∀ i : Fin 256, ok (i+12544) = true := by decide +kernel
private theorem piece12544 (i : Nat) (lo : 12544≤i) (hi : i<12800) : ok i = true := by
  have t := block12544 ⟨i-12544,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block12800 : ∀ i : Fin 256, ok (i+12800) = true := by decide +kernel
private theorem piece12800 (i : Nat) (lo : 12800≤i) (hi : i<13056) : ok i = true := by
  have t := block12800 ⟨i-12800,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block13056 : ∀ i : Fin 256, ok (i+13056) = true := by decide +kernel
private theorem piece13056 (i : Nat) (lo : 13056≤i) (hi : i<13312) : ok i = true := by
  have t := block13056 ⟨i-13056,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart048 (i : Nat) (lo : 12288≤i) (hi : i<13312) : (triTest i) = true := (joinRanges (joinRanges piece12288 piece12544) (joinRanges piece12800 piece13056)) i lo hi
end Folkman.Solution.RoundTwo.Record
