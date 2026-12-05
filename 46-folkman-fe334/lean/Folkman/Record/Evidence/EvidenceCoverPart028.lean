import Folkman.Record.Evidence.EvidenceCoverPart024
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block14336 : ∀ i : Fin 512, ok (i+14336) = true := by decide +kernel
private theorem piece14336 (i : Nat) (lo : 14336≤i) (hi : i<14848) : ok i = true := by
  have t := block14336 ⟨i-14336,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block14848 : ∀ i : Fin 512, ok (i+14848) = true := by decide +kernel
private theorem piece14848 (i : Nat) (lo : 14848≤i) (hi : i<15360) : ok i = true := by
  have t := block14848 ⟨i-14848,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block15360 : ∀ i : Fin 512, ok (i+15360) = true := by decide +kernel
private theorem piece15360 (i : Nat) (lo : 15360≤i) (hi : i<15872) : ok i = true := by
  have t := block15360 ⟨i-15360,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block15872 : ∀ i : Fin 512, ok (i+15872) = true := by decide +kernel
private theorem piece15872 (i : Nat) (lo : 15872≤i) (hi : i<16384) : ok i = true := by
  have t := block15872 ⟨i-15872,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart028 (i : Nat) (lo : 14336≤i) (hi : i<16384) : (found i) = true := (joinRanges (joinRanges piece14336 piece14848) (joinRanges piece15360 piece15872)) i lo hi
end Folkman.Solution.RoundTwo.Record
