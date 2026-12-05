import Folkman.Record.Evidence.EvidenceTrianglePart060
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block16384 : ∀ i : Fin 256, ok (i+16384) = true := by decide +kernel
private theorem piece16384 (i : Nat) (lo : 16384≤i) (hi : i<16640) : ok i = true := by
  have t := block16384 ⟨i-16384,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block16640 : ∀ i : Fin 256, ok (i+16640) = true := by decide +kernel
private theorem piece16640 (i : Nat) (lo : 16640≤i) (hi : i<16896) : ok i = true := by
  have t := block16640 ⟨i-16640,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block16896 : ∀ i : Fin 256, ok (i+16896) = true := by decide +kernel
private theorem piece16896 (i : Nat) (lo : 16896≤i) (hi : i<17152) : ok i = true := by
  have t := block16896 ⟨i-16896,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block17152 : ∀ i : Fin 256, ok (i+17152) = true := by decide +kernel
private theorem piece17152 (i : Nat) (lo : 17152≤i) (hi : i<17408) : ok i = true := by
  have t := block17152 ⟨i-17152,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart064 (i : Nat) (lo : 16384≤i) (hi : i<17408) : (triTest i) = true := (joinRanges (joinRanges piece16384 piece16640) (joinRanges piece16896 piece17152)) i lo hi
end Folkman.Solution.RoundTwo.Record
