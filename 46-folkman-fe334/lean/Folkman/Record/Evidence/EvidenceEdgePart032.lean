import Folkman.Record.Evidence.EvidenceEdgePart028
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block2048 : ∀ i : Fin 64, ok (i+2048) = true := by decide +kernel
private theorem piece2048 (i : Nat) (lo : 2048≤i) (hi : i<2112) : ok i = true := by
  have t := block2048 ⟨i-2048,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2112 : ∀ i : Fin 64, ok (i+2112) = true := by decide +kernel
private theorem piece2112 (i : Nat) (lo : 2112≤i) (hi : i<2176) : ok i = true := by
  have t := block2112 ⟨i-2112,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2176 : ∀ i : Fin 64, ok (i+2176) = true := by decide +kernel
private theorem piece2176 (i : Nat) (lo : 2176≤i) (hi : i<2240) : ok i = true := by
  have t := block2176 ⟨i-2176,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2240 : ∀ i : Fin 64, ok (i+2240) = true := by decide +kernel
private theorem piece2240 (i : Nat) (lo : 2240≤i) (hi : i<2304) : ok i = true := by
  have t := block2240 ⟨i-2240,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart032 (i : Nat) (lo : 2048≤i) (hi : i<2304) : (seedValid i) = true := (joinRanges (joinRanges piece2048 piece2112) (joinRanges piece2176 piece2240)) i lo hi
end Folkman.Solution.RoundTwo.Record
