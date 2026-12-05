import Folkman.Record.Evidence.EvidenceCoverPart000
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block2048 : ∀ i : Fin 512, ok (i+2048) = true := by decide +kernel
private theorem piece2048 (i : Nat) (lo : 2048≤i) (hi : i<2560) : ok i = true := by
  have t := block2048 ⟨i-2048,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block2560 : ∀ i : Fin 512, ok (i+2560) = true := by decide +kernel
private theorem piece2560 (i : Nat) (lo : 2560≤i) (hi : i<3072) : ok i = true := by
  have t := block2560 ⟨i-2560,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3072 : ∀ i : Fin 512, ok (i+3072) = true := by decide +kernel
private theorem piece3072 (i : Nat) (lo : 3072≤i) (hi : i<3584) : ok i = true := by
  have t := block3072 ⟨i-3072,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block3584 : ∀ i : Fin 512, ok (i+3584) = true := by decide +kernel
private theorem piece3584 (i : Nat) (lo : 3584≤i) (hi : i<4096) : ok i = true := by
  have t := block3584 ⟨i-3584,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart004 (i : Nat) (lo : 2048≤i) (hi : i<4096) : (found i) = true := (joinRanges (joinRanges piece2048 piece2560) (joinRanges piece3072 piece3584)) i lo hi
end Folkman.Solution.RoundTwo.Record
