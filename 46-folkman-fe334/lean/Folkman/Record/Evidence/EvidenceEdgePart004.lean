import Folkman.Record.Evidence.EvidenceEdgePart000
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block256 : ∀ i : Fin 64, ok (i+256) = true := by decide +kernel
private theorem piece256 (i : Nat) (lo : 256≤i) (hi : i<320) : ok i = true := by
  have t := block256 ⟨i-256,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block320 : ∀ i : Fin 64, ok (i+320) = true := by decide +kernel
private theorem piece320 (i : Nat) (lo : 320≤i) (hi : i<384) : ok i = true := by
  have t := block320 ⟨i-320,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block384 : ∀ i : Fin 64, ok (i+384) = true := by decide +kernel
private theorem piece384 (i : Nat) (lo : 384≤i) (hi : i<448) : ok i = true := by
  have t := block384 ⟨i-384,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block448 : ∀ i : Fin 64, ok (i+448) = true := by decide +kernel
private theorem piece448 (i : Nat) (lo : 448≤i) (hi : i<512) : ok i = true := by
  have t := block448 ⟨i-448,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart004 (i : Nat) (lo : 256≤i) (hi : i<512) : (seedValid i) = true := (joinRanges (joinRanges piece256 piece320) (joinRanges piece384 piece448)) i lo hi
end Folkman.Solution.RoundTwo.Record
