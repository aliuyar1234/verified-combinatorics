import Folkman.Record.Evidence.EvidenceCoverPart020
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block12288 : ∀ i : Fin 512, ok (i+12288) = true := by decide +kernel
private theorem piece12288 (i : Nat) (lo : 12288≤i) (hi : i<12800) : ok i = true := by
  have t := block12288 ⟨i-12288,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block12800 : ∀ i : Fin 512, ok (i+12800) = true := by decide +kernel
private theorem piece12800 (i : Nat) (lo : 12800≤i) (hi : i<13312) : ok i = true := by
  have t := block12800 ⟨i-12800,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block13312 : ∀ i : Fin 512, ok (i+13312) = true := by decide +kernel
private theorem piece13312 (i : Nat) (lo : 13312≤i) (hi : i<13824) : ok i = true := by
  have t := block13312 ⟨i-13312,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block13824 : ∀ i : Fin 512, ok (i+13824) = true := by decide +kernel
private theorem piece13824 (i : Nat) (lo : 13824≤i) (hi : i<14336) : ok i = true := by
  have t := block13824 ⟨i-13824,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart024 (i : Nat) (lo : 12288≤i) (hi : i<14336) : (found i) = true := (joinRanges (joinRanges piece12288 piece12800) (joinRanges piece13312 piece13824)) i lo hi
end Folkman.Solution.RoundTwo.Record
