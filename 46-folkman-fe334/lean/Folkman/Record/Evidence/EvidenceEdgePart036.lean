import Folkman.Record.Evidence.EvidenceEdgePart032
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block2304 : ∀ i : Fin 64, ok (i+2304) = true := by decide +kernel
private theorem piece2304 (i : Nat) (lo : 2304≤i) (hi : i<2368) : ok i = true := by
  have t := block2304 ⟨i-2304,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2368 : ∀ i : Fin 64, ok (i+2368) = true := by decide +kernel
private theorem piece2368 (i : Nat) (lo : 2368≤i) (hi : i<2432) : ok i = true := by
  have t := block2368 ⟨i-2368,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2432 : ∀ i : Fin 64, ok (i+2432) = true := by decide +kernel
private theorem piece2432 (i : Nat) (lo : 2432≤i) (hi : i<2496) : ok i = true := by
  have t := block2432 ⟨i-2432,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2496 : ∀ i : Fin 64, ok (i+2496) = true := by decide +kernel
private theorem piece2496 (i : Nat) (lo : 2496≤i) (hi : i<2560) : ok i = true := by
  have t := block2496 ⟨i-2496,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart036 (i : Nat) (lo : 2304≤i) (hi : i<2560) : (seedValid i) = true := (joinRanges (joinRanges piece2304 piece2368) (joinRanges piece2432 piece2496)) i lo hi
end Folkman.Solution.RoundTwo.Record
