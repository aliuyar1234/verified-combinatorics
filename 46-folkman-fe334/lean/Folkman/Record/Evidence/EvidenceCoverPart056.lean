import Folkman.Record.Evidence.EvidenceCoverPart052
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block28672 : ∀ i : Fin 512, ok (i+28672) = true := by decide +kernel
private theorem piece28672 (i : Nat) (lo : 28672≤i) (hi : i<29184) : ok i = true := by
  have t := block28672 ⟨i-28672,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block29184 : ∀ i : Fin 512, ok (i+29184) = true := by decide +kernel
private theorem piece29184 (i : Nat) (lo : 29184≤i) (hi : i<29696) : ok i = true := by
  have t := block29184 ⟨i-29184,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block29696 : ∀ i : Fin 512, ok (i+29696) = true := by decide +kernel
private theorem piece29696 (i : Nat) (lo : 29696≤i) (hi : i<30208) : ok i = true := by
  have t := block29696 ⟨i-29696,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block30208 : ∀ i : Fin 512, ok (i+30208) = true := by decide +kernel
private theorem piece30208 (i : Nat) (lo : 30208≤i) (hi : i<30720) : ok i = true := by
  have t := block30208 ⟨i-30208,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart056 (i : Nat) (lo : 28672≤i) (hi : i<30720) : (found i) = true := (joinRanges (joinRanges piece28672 piece29184) (joinRanges piece29696 piece30208)) i lo hi
end Folkman.Solution.RoundTwo.Record
