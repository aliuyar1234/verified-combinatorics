import Folkman.Record.Evidence.EvidenceCoverPart060
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block32768 : ∀ i : Fin 512, ok (i+32768) = true := by decide +kernel
private theorem piece32768 (i : Nat) (lo : 32768≤i) (hi : i<33280) : ok i = true := by
  have t := block32768 ⟨i-32768,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block33280 : ∀ i : Fin 512, ok (i+33280) = true := by decide +kernel
private theorem piece33280 (i : Nat) (lo : 33280≤i) (hi : i<33792) : ok i = true := by
  have t := block33280 ⟨i-33280,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block33792 : ∀ i : Fin 512, ok (i+33792) = true := by decide +kernel
private theorem piece33792 (i : Nat) (lo : 33792≤i) (hi : i<34304) : ok i = true := by
  have t := block33792 ⟨i-33792,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block34304 : ∀ i : Fin 512, ok (i+34304) = true := by decide +kernel
private theorem piece34304 (i : Nat) (lo : 34304≤i) (hi : i<34816) : ok i = true := by
  have t := block34304 ⟨i-34304,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart064 (i : Nat) (lo : 32768≤i) (hi : i<34816) : (found i) = true := (joinRanges (joinRanges piece32768 piece33280) (joinRanges piece33792 piece34304)) i lo hi
end Folkman.Solution.RoundTwo.Record
