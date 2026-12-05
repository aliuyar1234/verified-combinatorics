import Folkman.Record.Evidence.EvidenceTrianglePart020
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block6144 : ∀ i : Fin 256, ok (i+6144) = true := by decide +kernel
private theorem piece6144 (i : Nat) (lo : 6144≤i) (hi : i<6400) : ok i = true := by
  have t := block6144 ⟨i-6144,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block6400 : ∀ i : Fin 256, ok (i+6400) = true := by decide +kernel
private theorem piece6400 (i : Nat) (lo : 6400≤i) (hi : i<6656) : ok i = true := by
  have t := block6400 ⟨i-6400,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block6656 : ∀ i : Fin 256, ok (i+6656) = true := by decide +kernel
private theorem piece6656 (i : Nat) (lo : 6656≤i) (hi : i<6912) : ok i = true := by
  have t := block6656 ⟨i-6656,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block6912 : ∀ i : Fin 256, ok (i+6912) = true := by decide +kernel
private theorem piece6912 (i : Nat) (lo : 6912≤i) (hi : i<7168) : ok i = true := by
  have t := block6912 ⟨i-6912,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart024 (i : Nat) (lo : 6144≤i) (hi : i<7168) : (triTest i) = true := (joinRanges (joinRanges piece6144 piece6400) (joinRanges piece6656 piece6912)) i lo hi
end Folkman.Solution.RoundTwo.Record
