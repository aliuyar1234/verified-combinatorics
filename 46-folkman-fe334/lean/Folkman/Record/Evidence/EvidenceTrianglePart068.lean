import Folkman.Record.Evidence.EvidenceTrianglePart064
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block17408 : ∀ i : Fin 256, ok (i+17408) = true := by decide +kernel
private theorem piece17408 (i : Nat) (lo : 17408≤i) (hi : i<17664) : ok i = true := by
  have t := block17408 ⟨i-17408,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block17664 : ∀ i : Fin 256, ok (i+17664) = true := by decide +kernel
private theorem piece17664 (i : Nat) (lo : 17664≤i) (hi : i<17920) : ok i = true := by
  have t := block17664 ⟨i-17664,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block17920 : ∀ i : Fin 256, ok (i+17920) = true := by decide +kernel
private theorem piece17920 (i : Nat) (lo : 17920≤i) (hi : i<18176) : ok i = true := by
  have t := block17920 ⟨i-17920,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block18176 : ∀ i : Fin 256, ok (i+18176) = true := by decide +kernel
private theorem piece18176 (i : Nat) (lo : 18176≤i) (hi : i<18432) : ok i = true := by
  have t := block18176 ⟨i-18176,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart068 (i : Nat) (lo : 17408≤i) (hi : i<18432) : (triTest i) = true := (joinRanges (joinRanges piece17408 piece17664) (joinRanges piece17920 piece18176)) i lo hi
end Folkman.Solution.RoundTwo.Record
