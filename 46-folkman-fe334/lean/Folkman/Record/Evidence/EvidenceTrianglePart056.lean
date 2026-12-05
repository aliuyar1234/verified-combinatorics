import Folkman.Record.Evidence.EvidenceTrianglePart052
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block14336 : ∀ i : Fin 256, ok (i+14336) = true := by decide +kernel
private theorem piece14336 (i : Nat) (lo : 14336≤i) (hi : i<14592) : ok i = true := by
  have t := block14336 ⟨i-14336,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block14592 : ∀ i : Fin 256, ok (i+14592) = true := by decide +kernel
private theorem piece14592 (i : Nat) (lo : 14592≤i) (hi : i<14848) : ok i = true := by
  have t := block14592 ⟨i-14592,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block14848 : ∀ i : Fin 256, ok (i+14848) = true := by decide +kernel
private theorem piece14848 (i : Nat) (lo : 14848≤i) (hi : i<15104) : ok i = true := by
  have t := block14848 ⟨i-14848,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block15104 : ∀ i : Fin 256, ok (i+15104) = true := by decide +kernel
private theorem piece15104 (i : Nat) (lo : 15104≤i) (hi : i<15360) : ok i = true := by
  have t := block15104 ⟨i-15104,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart056 (i : Nat) (lo : 14336≤i) (hi : i<15360) : (triTest i) = true := (joinRanges (joinRanges piece14336 piece14592) (joinRanges piece14848 piece15104)) i lo hi
end Folkman.Solution.RoundTwo.Record
