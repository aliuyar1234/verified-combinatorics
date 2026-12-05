import Folkman.Record.Evidence.EvidenceEdgePart036
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block2560 : ∀ i : Fin 64, ok (i+2560) = true := by decide +kernel
private theorem piece2560 (i : Nat) (lo : 2560≤i) (hi : i<2624) : ok i = true := by
  have t := block2560 ⟨i-2560,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2624 : ∀ i : Fin 64, ok (i+2624) = true := by decide +kernel
private theorem piece2624 (i : Nat) (lo : 2624≤i) (hi : i<2688) : ok i = true := by
  have t := block2624 ⟨i-2624,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2688 : ∀ i : Fin 64, ok (i+2688) = true := by decide +kernel
private theorem piece2688 (i : Nat) (lo : 2688≤i) (hi : i<2752) : ok i = true := by
  have t := block2688 ⟨i-2688,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2752 : ∀ i : Fin 64, ok (i+2752) = true := by decide +kernel
private theorem piece2752 (i : Nat) (lo : 2752≤i) (hi : i<2816) : ok i = true := by
  have t := block2752 ⟨i-2752,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart040 (i : Nat) (lo : 2560≤i) (hi : i<2816) : (seedValid i) = true := (joinRanges (joinRanges piece2560 piece2624) (joinRanges piece2688 piece2752)) i lo hi
end Folkman.Solution.RoundTwo.Record
