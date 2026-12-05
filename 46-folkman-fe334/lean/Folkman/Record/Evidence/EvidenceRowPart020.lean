import Folkman.Record.Evidence.EvidenceRowPart016
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block2560 : ∀ i : Fin 128, ok (i+2560) = true := by decide +kernel
private theorem piece2560 (i : Nat) (lo : 2560≤i) (hi : i<2688) : ok i = true := by
  have t := block2560 ⟨i-2560,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2688 : ∀ i : Fin 128, ok (i+2688) = true := by decide +kernel
private theorem piece2688 (i : Nat) (lo : 2688≤i) (hi : i<2816) : ok i = true := by
  have t := block2688 ⟨i-2688,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2816 : ∀ i : Fin 128, ok (i+2816) = true := by decide +kernel
private theorem piece2816 (i : Nat) (lo : 2816≤i) (hi : i<2944) : ok i = true := by
  have t := block2816 ⟨i-2816,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2944 : ∀ i : Fin 128, ok (i+2944) = true := by decide +kernel
private theorem piece2944 (i : Nat) (lo : 2944≤i) (hi : i<3072) : ok i = true := by
  have t := block2944 ⟨i-2944,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart020 (i : Nat) (lo : 2560≤i) (hi : i<3072) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece2560 piece2688) (joinRanges piece2816 piece2944)) i lo hi
end Folkman.Solution.RoundTwo.Record
