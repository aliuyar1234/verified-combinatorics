import Folkman.Record.Evidence.EvidenceRowPart004
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block1024 : ∀ i : Fin 128, ok (i+1024) = true := by decide +kernel
private theorem piece1024 (i : Nat) (lo : 1024≤i) (hi : i<1152) : ok i = true := by
  have t := block1024 ⟨i-1024,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1152 : ∀ i : Fin 128, ok (i+1152) = true := by decide +kernel
private theorem piece1152 (i : Nat) (lo : 1152≤i) (hi : i<1280) : ok i = true := by
  have t := block1152 ⟨i-1152,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1280 : ∀ i : Fin 128, ok (i+1280) = true := by decide +kernel
private theorem piece1280 (i : Nat) (lo : 1280≤i) (hi : i<1408) : ok i = true := by
  have t := block1280 ⟨i-1280,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1408 : ∀ i : Fin 128, ok (i+1408) = true := by decide +kernel
private theorem piece1408 (i : Nat) (lo : 1408≤i) (hi : i<1536) : ok i = true := by
  have t := block1408 ⟨i-1408,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart008 (i : Nat) (lo : 1024≤i) (hi : i<1536) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece1024 piece1152) (joinRanges piece1280 piece1408)) i lo hi
end Folkman.Solution.RoundTwo.Record
