import Folkman.Record.Evidence.EvidenceRowPart008
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
private theorem block1536 : ∀ i : Fin 128, ok (i+1536) = true := by decide +kernel
private theorem piece1536 (i : Nat) (lo : 1536≤i) (hi : i<1664) : ok i = true := by
  have t := block1536 ⟨i-1536,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1664 : ∀ i : Fin 128, ok (i+1664) = true := by decide +kernel
private theorem piece1664 (i : Nat) (lo : 1664≤i) (hi : i<1792) : ok i = true := by
  have t := block1664 ⟨i-1664,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1792 : ∀ i : Fin 128, ok (i+1792) = true := by decide +kernel
private theorem piece1792 (i : Nat) (lo : 1792≤i) (hi : i<1920) : ok i = true := by
  have t := block1792 ⟨i-1792,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1920 : ∀ i : Fin 128, ok (i+1920) = true := by decide +kernel
private theorem piece1920 (i : Nat) (lo : 1920≤i) (hi : i<2048) : ok i = true := by
  have t := block1920 ⟨i-1920,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceRowPart012 (i : Nat) (lo : 1536≤i) (hi : i<2048) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges piece1536 piece1664) (joinRanges piece1792 piece1920)) i lo hi
end Folkman.Solution.RoundTwo.Record
