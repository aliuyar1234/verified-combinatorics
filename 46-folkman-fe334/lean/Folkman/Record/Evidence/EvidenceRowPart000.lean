import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block0 : ∀ i : Fin 128, ok (i+0) = true := by decide +kernel
private theorem piece0 (i : Nat) (lo : 0≤i) (hi : i<128) : ok i = true := by
  have t := block0 ⟨i-0,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block128 : ∀ i : Fin 128, ok (i+128) = true := by decide +kernel
private theorem piece128 (i : Nat) (lo : 128≤i) (hi : i<256) : ok i = true := by
  have t := block128 ⟨i-128,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block256 : ∀ i : Fin 128, ok (i+256) = true := by decide +kernel
private theorem piece256 (i : Nat) (lo : 256≤i) (hi : i<384) : ok i = true := by
  have t := block256 ⟨i-256,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block384 : ∀ i : Fin 128, ok (i+384) = true := by decide +kernel
private theorem piece384 (i : Nat) (lo : 384≤i) (hi : i<512) : ok i = true := by
  have t := block384 ⟨i-384,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart000 (i : Nat) (lo : 0≤i) (hi : i<512) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece0 piece128) (joinRanges piece256 piece384)) i lo hi
end Folkman.Solution.RoundTwo.Record
