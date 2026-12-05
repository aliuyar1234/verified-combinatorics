import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block0 : ∀ i : Fin 256, ok (i+0) = true := by decide +kernel
private theorem piece0 (i : Nat) (lo : 0≤i) (hi : i<256) : ok i = true := by
  have t := block0 ⟨i-0,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block256 : ∀ i : Fin 256, ok (i+256) = true := by decide +kernel
private theorem piece256 (i : Nat) (lo : 256≤i) (hi : i<512) : ok i = true := by
  have t := block256 ⟨i-256,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block512 : ∀ i : Fin 256, ok (i+512) = true := by decide +kernel
private theorem piece512 (i : Nat) (lo : 512≤i) (hi : i<768) : ok i = true := by
  have t := block512 ⟨i-512,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block768 : ∀ i : Fin 256, ok (i+768) = true := by decide +kernel
private theorem piece768 (i : Nat) (lo : 768≤i) (hi : i<1024) : ok i = true := by
  have t := block768 ⟨i-768,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart000 (i : Nat) (lo : 0≤i) (hi : i<1024) : (triTest i) = true := (joinRanges (joinRanges piece0 piece256) (joinRanges piece512 piece768)) i lo hi
end Folkman.Solution.RoundTwo.Record
