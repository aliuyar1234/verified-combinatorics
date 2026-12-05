import Folkman.Record.Evidence.EvidenceTrianglePart004
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block2048 : ∀ i : Fin 256, ok (i+2048) = true := by decide +kernel
private theorem piece2048 (i : Nat) (lo : 2048≤i) (hi : i<2304) : ok i = true := by
  have t := block2048 ⟨i-2048,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2304 : ∀ i : Fin 256, ok (i+2304) = true := by decide +kernel
private theorem piece2304 (i : Nat) (lo : 2304≤i) (hi : i<2560) : ok i = true := by
  have t := block2304 ⟨i-2304,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2560 : ∀ i : Fin 256, ok (i+2560) = true := by decide +kernel
private theorem piece2560 (i : Nat) (lo : 2560≤i) (hi : i<2816) : ok i = true := by
  have t := block2560 ⟨i-2560,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2816 : ∀ i : Fin 256, ok (i+2816) = true := by decide +kernel
private theorem piece2816 (i : Nat) (lo : 2816≤i) (hi : i<3072) : ok i = true := by
  have t := block2816 ⟨i-2816,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart008 (i : Nat) (lo : 2048≤i) (hi : i<3072) : (triTest i) = true := (joinRanges (joinRanges piece2048 piece2304) (joinRanges piece2560 piece2816)) i lo hi
end Folkman.Solution.RoundTwo.Record
