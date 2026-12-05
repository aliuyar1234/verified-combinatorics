import Folkman.Record.Evidence.EvidenceEdgePart020
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block1536 : ∀ i : Fin 64, ok (i+1536) = true := by decide +kernel
private theorem piece1536 (i : Nat) (lo : 1536≤i) (hi : i<1600) : ok i = true := by
  have t := block1536 ⟨i-1536,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1600 : ∀ i : Fin 64, ok (i+1600) = true := by decide +kernel
private theorem piece1600 (i : Nat) (lo : 1600≤i) (hi : i<1664) : ok i = true := by
  have t := block1600 ⟨i-1600,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1664 : ∀ i : Fin 64, ok (i+1664) = true := by decide +kernel
private theorem piece1664 (i : Nat) (lo : 1664≤i) (hi : i<1728) : ok i = true := by
  have t := block1664 ⟨i-1664,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1728 : ∀ i : Fin 64, ok (i+1728) = true := by decide +kernel
private theorem piece1728 (i : Nat) (lo : 1728≤i) (hi : i<1792) : ok i = true := by
  have t := block1728 ⟨i-1728,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart024 (i : Nat) (lo : 1536≤i) (hi : i<1792) : (seedValid i) = true := (joinRanges (joinRanges piece1536 piece1600) (joinRanges piece1664 piece1728)) i lo hi
end Folkman.Solution.RoundTwo.Record
