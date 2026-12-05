import Folkman.Record.Evidence.EvidenceTrianglePart024
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block7168 : ∀ i : Fin 256, ok (i+7168) = true := by decide +kernel
private theorem piece7168 (i : Nat) (lo : 7168≤i) (hi : i<7424) : ok i = true := by
  have t := block7168 ⟨i-7168,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block7424 : ∀ i : Fin 256, ok (i+7424) = true := by decide +kernel
private theorem piece7424 (i : Nat) (lo : 7424≤i) (hi : i<7680) : ok i = true := by
  have t := block7424 ⟨i-7424,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block7680 : ∀ i : Fin 256, ok (i+7680) = true := by decide +kernel
private theorem piece7680 (i : Nat) (lo : 7680≤i) (hi : i<7936) : ok i = true := by
  have t := block7680 ⟨i-7680,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block7936 : ∀ i : Fin 256, ok (i+7936) = true := by decide +kernel
private theorem piece7936 (i : Nat) (lo : 7936≤i) (hi : i<8192) : ok i = true := by
  have t := block7936 ⟨i-7936,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart028 (i : Nat) (lo : 7168≤i) (hi : i<8192) : (triTest i) = true := (joinRanges (joinRanges piece7168 piece7424) (joinRanges piece7680 piece7936)) i lo hi
end Folkman.Solution.RoundTwo.Record
