import Folkman.Record.Evidence.EvidenceCoverPart092
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block49152 : ∀ i : Fin 512, ok (i+49152) = true := by decide +kernel
private theorem piece49152 (i : Nat) (lo : 49152≤i) (hi : i<49664) : ok i = true := by
  have t := block49152 ⟨i-49152,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block49664 : ∀ i : Fin 512, ok (i+49664) = true := by decide +kernel
private theorem piece49664 (i : Nat) (lo : 49664≤i) (hi : i<50176) : ok i = true := by
  have t := block49664 ⟨i-49664,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block50176 : ∀ i : Fin 512, ok (i+50176) = true := by decide +kernel
private theorem piece50176 (i : Nat) (lo : 50176≤i) (hi : i<50688) : ok i = true := by
  have t := block50176 ⟨i-50176,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block50688 : ∀ i : Fin 512, ok (i+50688) = true := by decide +kernel
private theorem piece50688 (i : Nat) (lo : 50688≤i) (hi : i<51200) : ok i = true := by
  have t := block50688 ⟨i-50688,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart096 (i : Nat) (lo : 49152≤i) (hi : i<51200) : (found i) = true := (joinRanges (joinRanges piece49152 piece49664) (joinRanges piece50176 piece50688)) i lo hi
end Folkman.Solution.RoundTwo.Record
