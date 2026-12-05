import Folkman.Record.Evidence.EvidenceRowPart012
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block2048 : ∀ i : Fin 128, ok (i+2048) = true := by decide +kernel
private theorem piece2048 (i : Nat) (lo : 2048≤i) (hi : i<2176) : ok i = true := by
  have t := block2048 ⟨i-2048,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2176 : ∀ i : Fin 128, ok (i+2176) = true := by decide +kernel
private theorem piece2176 (i : Nat) (lo : 2176≤i) (hi : i<2304) : ok i = true := by
  have t := block2176 ⟨i-2176,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2304 : ∀ i : Fin 128, ok (i+2304) = true := by decide +kernel
private theorem piece2304 (i : Nat) (lo : 2304≤i) (hi : i<2432) : ok i = true := by
  have t := block2304 ⟨i-2304,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2432 : ∀ i : Fin 128, ok (i+2432) = true := by decide +kernel
private theorem piece2432 (i : Nat) (lo : 2432≤i) (hi : i<2560) : ok i = true := by
  have t := block2432 ⟨i-2432,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart016 (i : Nat) (lo : 2048≤i) (hi : i<2560) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece2048 piece2176) (joinRanges piece2304 piece2432)) i lo hi
end Folkman.Solution.RoundTwo.Record
