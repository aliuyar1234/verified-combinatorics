import Folkman.Record.Evidence.EvidenceEdgePart016
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block1280 : ∀ i : Fin 64, ok (i+1280) = true := by decide +kernel
private theorem piece1280 (i : Nat) (lo : 1280≤i) (hi : i<1344) : ok i = true := by
  have t := block1280 ⟨i-1280,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1344 : ∀ i : Fin 64, ok (i+1344) = true := by decide +kernel
private theorem piece1344 (i : Nat) (lo : 1344≤i) (hi : i<1408) : ok i = true := by
  have t := block1344 ⟨i-1344,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1408 : ∀ i : Fin 64, ok (i+1408) = true := by decide +kernel
private theorem piece1408 (i : Nat) (lo : 1408≤i) (hi : i<1472) : ok i = true := by
  have t := block1408 ⟨i-1408,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1472 : ∀ i : Fin 64, ok (i+1472) = true := by decide +kernel
private theorem piece1472 (i : Nat) (lo : 1472≤i) (hi : i<1536) : ok i = true := by
  have t := block1472 ⟨i-1472,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart020 (i : Nat) (lo : 1280≤i) (hi : i<1536) : (seedValid i) = true := (joinRanges (joinRanges piece1280 piece1344) (joinRanges piece1408 piece1472)) i lo hi
end Folkman.Solution.RoundTwo.Record
