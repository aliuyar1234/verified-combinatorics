import Folkman.Record.Evidence.EvidenceCoverPart008
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block6144 : ∀ i : Fin 512, ok (i+6144) = true := by decide +kernel
private theorem piece6144 (i : Nat) (lo : 6144≤i) (hi : i<6656) : ok i = true := by
  have t := block6144 ⟨i-6144,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block6656 : ∀ i : Fin 512, ok (i+6656) = true := by decide +kernel
private theorem piece6656 (i : Nat) (lo : 6656≤i) (hi : i<7168) : ok i = true := by
  have t := block6656 ⟨i-6656,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block7168 : ∀ i : Fin 512, ok (i+7168) = true := by decide +kernel
private theorem piece7168 (i : Nat) (lo : 7168≤i) (hi : i<7680) : ok i = true := by
  have t := block7168 ⟨i-7168,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block7680 : ∀ i : Fin 512, ok (i+7680) = true := by decide +kernel
private theorem piece7680 (i : Nat) (lo : 7680≤i) (hi : i<8192) : ok i = true := by
  have t := block7680 ⟨i-7680,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart012 (i : Nat) (lo : 6144≤i) (hi : i<8192) : (found i) = true := (joinRanges (joinRanges piece6144 piece6656) (joinRanges piece7168 piece7680)) i lo hi
end Folkman.Solution.RoundTwo.Record
