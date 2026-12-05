import Folkman.Record.Evidence.EvidenceEdgePart044
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block3072 : ∀ i : Fin 64, ok (i+3072) = true := by decide +kernel
private theorem piece3072 (i : Nat) (lo : 3072≤i) (hi : i<3136) : ok i = true := by
  have t := block3072 ⟨i-3072,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3136 : ∀ i : Fin 64, ok (i+3136) = true := by decide +kernel
private theorem piece3136 (i : Nat) (lo : 3136≤i) (hi : i<3200) : ok i = true := by
  have t := block3136 ⟨i-3136,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3200 : ∀ i : Fin 35, ok (i+3200) = true := by decide +kernel
private theorem piece3200 (i : Nat) (lo : 3200≤i) (hi : i<3235) : ok i = true := by
  have t := block3200 ⟨i-3200,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart048 (i : Nat) (lo : 3072≤i) (hi : i<3235) : (seedValid i) = true := (joinRanges piece3072 (joinRanges piece3136 piece3200)) i lo hi
end Folkman.Solution.RoundTwo.Record
