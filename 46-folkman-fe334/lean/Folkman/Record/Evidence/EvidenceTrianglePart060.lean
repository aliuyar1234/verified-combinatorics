import Folkman.Record.Evidence.EvidenceTrianglePart056
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block15360 : ∀ i : Fin 256, ok (i+15360) = true := by decide +kernel
private theorem piece15360 (i : Nat) (lo : 15360≤i) (hi : i<15616) : ok i = true := by
  have t := block15360 ⟨i-15360,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block15616 : ∀ i : Fin 256, ok (i+15616) = true := by decide +kernel
private theorem piece15616 (i : Nat) (lo : 15616≤i) (hi : i<15872) : ok i = true := by
  have t := block15616 ⟨i-15616,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block15872 : ∀ i : Fin 256, ok (i+15872) = true := by decide +kernel
private theorem piece15872 (i : Nat) (lo : 15872≤i) (hi : i<16128) : ok i = true := by
  have t := block15872 ⟨i-15872,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block16128 : ∀ i : Fin 256, ok (i+16128) = true := by decide +kernel
private theorem piece16128 (i : Nat) (lo : 16128≤i) (hi : i<16384) : ok i = true := by
  have t := block16128 ⟨i-16128,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart060 (i : Nat) (lo : 15360≤i) (hi : i<16384) : (triTest i) = true := (joinRanges (joinRanges piece15360 piece15616) (joinRanges piece15872 piece16128)) i lo hi
end Folkman.Solution.RoundTwo.Record
