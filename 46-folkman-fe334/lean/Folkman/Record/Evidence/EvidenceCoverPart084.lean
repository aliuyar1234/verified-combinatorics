import Folkman.Record.Evidence.EvidenceCoverPart080
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block43008 : ∀ i : Fin 512, ok (i+43008) = true := by decide +kernel
private theorem piece43008 (i : Nat) (lo : 43008≤i) (hi : i<43520) : ok i = true := by
  have t := block43008 ⟨i-43008,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block43520 : ∀ i : Fin 512, ok (i+43520) = true := by decide +kernel
private theorem piece43520 (i : Nat) (lo : 43520≤i) (hi : i<44032) : ok i = true := by
  have t := block43520 ⟨i-43520,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block44032 : ∀ i : Fin 512, ok (i+44032) = true := by decide +kernel
private theorem piece44032 (i : Nat) (lo : 44032≤i) (hi : i<44544) : ok i = true := by
  have t := block44032 ⟨i-44032,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block44544 : ∀ i : Fin 512, ok (i+44544) = true := by decide +kernel
private theorem piece44544 (i : Nat) (lo : 44544≤i) (hi : i<45056) : ok i = true := by
  have t := block44544 ⟨i-44544,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart084 (i : Nat) (lo : 43008≤i) (hi : i<45056) : (found i) = true := (joinRanges (joinRanges piece43008 piece43520) (joinRanges piece44032 piece44544)) i lo hi
end Folkman.Solution.RoundTwo.Record
