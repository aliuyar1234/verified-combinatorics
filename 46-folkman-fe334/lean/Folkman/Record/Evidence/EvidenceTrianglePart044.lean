import Folkman.Record.Evidence.EvidenceTrianglePart040
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block11264 : ∀ i : Fin 256, ok (i+11264) = true := by decide +kernel
private theorem piece11264 (i : Nat) (lo : 11264≤i) (hi : i<11520) : ok i = true := by
  have t := block11264 ⟨i-11264,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block11520 : ∀ i : Fin 256, ok (i+11520) = true := by decide +kernel
private theorem piece11520 (i : Nat) (lo : 11520≤i) (hi : i<11776) : ok i = true := by
  have t := block11520 ⟨i-11520,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block11776 : ∀ i : Fin 256, ok (i+11776) = true := by decide +kernel
private theorem piece11776 (i : Nat) (lo : 11776≤i) (hi : i<12032) : ok i = true := by
  have t := block11776 ⟨i-11776,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block12032 : ∀ i : Fin 256, ok (i+12032) = true := by decide +kernel
private theorem piece12032 (i : Nat) (lo : 12032≤i) (hi : i<12288) : ok i = true := by
  have t := block12032 ⟨i-12032,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart044 (i : Nat) (lo : 11264≤i) (hi : i<12288) : (triTest i) = true := (joinRanges (joinRanges piece11264 piece11520) (joinRanges piece11776 piece12032)) i lo hi
end Folkman.Solution.RoundTwo.Record
