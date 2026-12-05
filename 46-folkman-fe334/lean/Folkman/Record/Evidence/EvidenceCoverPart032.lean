import Folkman.Record.Evidence.EvidenceCoverPart028
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block16384 : ∀ i : Fin 512, ok (i+16384) = true := by decide +kernel
private theorem piece16384 (i : Nat) (lo : 16384≤i) (hi : i<16896) : ok i = true := by
  have t := block16384 ⟨i-16384,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block16896 : ∀ i : Fin 512, ok (i+16896) = true := by decide +kernel
private theorem piece16896 (i : Nat) (lo : 16896≤i) (hi : i<17408) : ok i = true := by
  have t := block16896 ⟨i-16896,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block17408 : ∀ i : Fin 512, ok (i+17408) = true := by decide +kernel
private theorem piece17408 (i : Nat) (lo : 17408≤i) (hi : i<17920) : ok i = true := by
  have t := block17408 ⟨i-17408,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block17920 : ∀ i : Fin 512, ok (i+17920) = true := by decide +kernel
private theorem piece17920 (i : Nat) (lo : 17920≤i) (hi : i<18432) : ok i = true := by
  have t := block17920 ⟨i-17920,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart032 (i : Nat) (lo : 16384≤i) (hi : i<18432) : (found i) = true := (joinRanges (joinRanges piece16384 piece16896) (joinRanges piece17408 piece17920)) i lo hi
end Folkman.Solution.RoundTwo.Record
