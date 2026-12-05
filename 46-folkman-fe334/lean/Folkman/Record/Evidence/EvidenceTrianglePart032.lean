import Folkman.Record.Evidence.EvidenceTrianglePart028
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block8192 : ∀ i : Fin 256, ok (i+8192) = true := by decide +kernel
private theorem piece8192 (i : Nat) (lo : 8192≤i) (hi : i<8448) : ok i = true := by
  have t := block8192 ⟨i-8192,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block8448 : ∀ i : Fin 256, ok (i+8448) = true := by decide +kernel
private theorem piece8448 (i : Nat) (lo : 8448≤i) (hi : i<8704) : ok i = true := by
  have t := block8448 ⟨i-8448,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block8704 : ∀ i : Fin 256, ok (i+8704) = true := by decide +kernel
private theorem piece8704 (i : Nat) (lo : 8704≤i) (hi : i<8960) : ok i = true := by
  have t := block8704 ⟨i-8704,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block8960 : ∀ i : Fin 256, ok (i+8960) = true := by decide +kernel
private theorem piece8960 (i : Nat) (lo : 8960≤i) (hi : i<9216) : ok i = true := by
  have t := block8960 ⟨i-8960,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart032 (i : Nat) (lo : 8192≤i) (hi : i<9216) : (triTest i) = true := (joinRanges (joinRanges piece8192 piece8448) (joinRanges piece8704 piece8960)) i lo hi
end Folkman.Solution.RoundTwo.Record
