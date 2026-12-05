import Folkman.Record.Evidence.EvidenceTrianglePart036
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block10240 : ∀ i : Fin 256, ok (i+10240) = true := by decide +kernel
private theorem piece10240 (i : Nat) (lo : 10240≤i) (hi : i<10496) : ok i = true := by
  have t := block10240 ⟨i-10240,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block10496 : ∀ i : Fin 256, ok (i+10496) = true := by decide +kernel
private theorem piece10496 (i : Nat) (lo : 10496≤i) (hi : i<10752) : ok i = true := by
  have t := block10496 ⟨i-10496,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block10752 : ∀ i : Fin 256, ok (i+10752) = true := by decide +kernel
private theorem piece10752 (i : Nat) (lo : 10752≤i) (hi : i<11008) : ok i = true := by
  have t := block10752 ⟨i-10752,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block11008 : ∀ i : Fin 256, ok (i+11008) = true := by decide +kernel
private theorem piece11008 (i : Nat) (lo : 11008≤i) (hi : i<11264) : ok i = true := by
  have t := block11008 ⟨i-11008,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart040 (i : Nat) (lo : 10240≤i) (hi : i<11264) : (triTest i) = true := (joinRanges (joinRanges piece10240 piece10496) (joinRanges piece10752 piece11008)) i lo hi
end Folkman.Solution.RoundTwo.Record
