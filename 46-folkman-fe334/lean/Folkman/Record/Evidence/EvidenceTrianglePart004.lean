import Folkman.Record.Evidence.EvidenceTrianglePart000
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block1024 : ∀ i : Fin 256, ok (i+1024) = true := by decide +kernel
private theorem piece1024 (i : Nat) (lo : 1024≤i) (hi : i<1280) : ok i = true := by
  have t := block1024 ⟨i-1024,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1280 : ∀ i : Fin 256, ok (i+1280) = true := by decide +kernel
private theorem piece1280 (i : Nat) (lo : 1280≤i) (hi : i<1536) : ok i = true := by
  have t := block1280 ⟨i-1280,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1536 : ∀ i : Fin 256, ok (i+1536) = true := by decide +kernel
private theorem piece1536 (i : Nat) (lo : 1536≤i) (hi : i<1792) : ok i = true := by
  have t := block1536 ⟨i-1536,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1792 : ∀ i : Fin 256, ok (i+1792) = true := by decide +kernel
private theorem piece1792 (i : Nat) (lo : 1792≤i) (hi : i<2048) : ok i = true := by
  have t := block1792 ⟨i-1792,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart004 (i : Nat) (lo : 1024≤i) (hi : i<2048) : (triTest i) = true := (joinRanges (joinRanges piece1024 piece1280) (joinRanges piece1536 piece1792)) i lo hi
end Folkman.Solution.RoundTwo.Record
