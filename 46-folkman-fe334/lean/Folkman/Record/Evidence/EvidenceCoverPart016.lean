import Folkman.Record.Evidence.EvidenceCoverPart012
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block8192 : ∀ i : Fin 512, ok (i+8192) = true := by decide +kernel
private theorem piece8192 (i : Nat) (lo : 8192≤i) (hi : i<8704) : ok i = true := by
  have t := block8192 ⟨i-8192,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block8704 : ∀ i : Fin 512, ok (i+8704) = true := by decide +kernel
private theorem piece8704 (i : Nat) (lo : 8704≤i) (hi : i<9216) : ok i = true := by
  have t := block8704 ⟨i-8704,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block9216 : ∀ i : Fin 512, ok (i+9216) = true := by decide +kernel
private theorem piece9216 (i : Nat) (lo : 9216≤i) (hi : i<9728) : ok i = true := by
  have t := block9216 ⟨i-9216,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block9728 : ∀ i : Fin 512, ok (i+9728) = true := by decide +kernel
private theorem piece9728 (i : Nat) (lo : 9728≤i) (hi : i<10240) : ok i = true := by
  have t := block9728 ⟨i-9728,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart016 (i : Nat) (lo : 8192≤i) (hi : i<10240) : (found i) = true := (joinRanges (joinRanges piece8192 piece8704) (joinRanges piece9216 piece9728)) i lo hi
end Folkman.Solution.RoundTwo.Record
