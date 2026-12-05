import Folkman.Record.Evidence.EvidenceCoverPart084
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block45056 : ∀ i : Fin 512, ok (i+45056) = true := by decide +kernel
private theorem piece45056 (i : Nat) (lo : 45056≤i) (hi : i<45568) : ok i = true := by
  have t := block45056 ⟨i-45056,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block45568 : ∀ i : Fin 512, ok (i+45568) = true := by decide +kernel
private theorem piece45568 (i : Nat) (lo : 45568≤i) (hi : i<46080) : ok i = true := by
  have t := block45568 ⟨i-45568,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block46080 : ∀ i : Fin 512, ok (i+46080) = true := by decide +kernel
private theorem piece46080 (i : Nat) (lo : 46080≤i) (hi : i<46592) : ok i = true := by
  have t := block46080 ⟨i-46080,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block46592 : ∀ i : Fin 512, ok (i+46592) = true := by decide +kernel
private theorem piece46592 (i : Nat) (lo : 46592≤i) (hi : i<47104) : ok i = true := by
  have t := block46592 ⟨i-46592,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart088 (i : Nat) (lo : 45056≤i) (hi : i<47104) : (found i) = true := (joinRanges (joinRanges piece45056 piece45568) (joinRanges piece46080 piece46592)) i lo hi
end Folkman.Solution.RoundTwo.Record
