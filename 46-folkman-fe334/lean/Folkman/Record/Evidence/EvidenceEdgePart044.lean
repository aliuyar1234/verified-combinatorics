import Folkman.Record.Evidence.EvidenceEdgePart040
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block2816 : ∀ i : Fin 64, ok (i+2816) = true := by decide +kernel
private theorem piece2816 (i : Nat) (lo : 2816≤i) (hi : i<2880) : ok i = true := by
  have t := block2816 ⟨i-2816,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2880 : ∀ i : Fin 64, ok (i+2880) = true := by decide +kernel
private theorem piece2880 (i : Nat) (lo : 2880≤i) (hi : i<2944) : ok i = true := by
  have t := block2880 ⟨i-2880,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2944 : ∀ i : Fin 64, ok (i+2944) = true := by decide +kernel
private theorem piece2944 (i : Nat) (lo : 2944≤i) (hi : i<3008) : ok i = true := by
  have t := block2944 ⟨i-2944,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3008 : ∀ i : Fin 64, ok (i+3008) = true := by decide +kernel
private theorem piece3008 (i : Nat) (lo : 3008≤i) (hi : i<3072) : ok i = true := by
  have t := block3008 ⟨i-3008,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart044 (i : Nat) (lo : 2816≤i) (hi : i<3072) : (seedValid i) = true := (joinRanges (joinRanges piece2816 piece2880) (joinRanges piece2944 piece3008)) i lo hi
end Folkman.Solution.RoundTwo.Record
