import Folkman.Record.Evidence.EvidenceCoverPart088
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block47104 : ∀ i : Fin 512, ok (i+47104) = true := by decide +kernel
private theorem piece47104 (i : Nat) (lo : 47104≤i) (hi : i<47616) : ok i = true := by
  have t := block47104 ⟨i-47104,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block47616 : ∀ i : Fin 512, ok (i+47616) = true := by decide +kernel
private theorem piece47616 (i : Nat) (lo : 47616≤i) (hi : i<48128) : ok i = true := by
  have t := block47616 ⟨i-47616,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block48128 : ∀ i : Fin 512, ok (i+48128) = true := by decide +kernel
private theorem piece48128 (i : Nat) (lo : 48128≤i) (hi : i<48640) : ok i = true := by
  have t := block48128 ⟨i-48128,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block48640 : ∀ i : Fin 512, ok (i+48640) = true := by decide +kernel
private theorem piece48640 (i : Nat) (lo : 48640≤i) (hi : i<49152) : ok i = true := by
  have t := block48640 ⟨i-48640,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart092 (i : Nat) (lo : 47104≤i) (hi : i<49152) : (found i) = true := (joinRanges (joinRanges piece47104 piece47616) (joinRanges piece48128 piece48640)) i lo hi
end Folkman.Solution.RoundTwo.Record
