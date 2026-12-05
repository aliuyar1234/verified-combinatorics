import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block0 : ∀ i : Fin 512, ok (i+0) = true := by decide +kernel
private theorem piece0 (i : Nat) (lo : 0≤i) (hi : i<512) : ok i = true := by
  have t := block0 ⟨i-0,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block512 : ∀ i : Fin 512, ok (i+512) = true := by decide +kernel
private theorem piece512 (i : Nat) (lo : 512≤i) (hi : i<1024) : ok i = true := by
  have t := block512 ⟨i-512,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1024 : ∀ i : Fin 512, ok (i+1024) = true := by decide +kernel
private theorem piece1024 (i : Nat) (lo : 1024≤i) (hi : i<1536) : ok i = true := by
  have t := block1024 ⟨i-1024,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1536 : ∀ i : Fin 512, ok (i+1536) = true := by decide +kernel
private theorem piece1536 (i : Nat) (lo : 1536≤i) (hi : i<2048) : ok i = true := by
  have t := block1536 ⟨i-1536,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart000 (i : Nat) (lo : 0≤i) (hi : i<2048) : (found i) = true := (joinRanges (joinRanges piece0 piece512) (joinRanges piece1024 piece1536)) i lo hi
end Folkman.Solution.RoundTwo.Record
