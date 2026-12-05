import Folkman.Record.Evidence.EvidenceEdgePart008
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block768 : ∀ i : Fin 64, ok (i+768) = true := by decide +kernel
private theorem piece768 (i : Nat) (lo : 768≤i) (hi : i<832) : ok i = true := by
  have t := block768 ⟨i-768,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block832 : ∀ i : Fin 64, ok (i+832) = true := by decide +kernel
private theorem piece832 (i : Nat) (lo : 832≤i) (hi : i<896) : ok i = true := by
  have t := block832 ⟨i-832,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block896 : ∀ i : Fin 64, ok (i+896) = true := by decide +kernel
private theorem piece896 (i : Nat) (lo : 896≤i) (hi : i<960) : ok i = true := by
  have t := block896 ⟨i-896,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block960 : ∀ i : Fin 64, ok (i+960) = true := by decide +kernel
private theorem piece960 (i : Nat) (lo : 960≤i) (hi : i<1024) : ok i = true := by
  have t := block960 ⟨i-960,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart012 (i : Nat) (lo : 768≤i) (hi : i<1024) : (seedValid i) = true := (joinRanges (joinRanges piece768 piece832) (joinRanges piece896 piece960)) i lo hi
end Folkman.Solution.RoundTwo.Record
