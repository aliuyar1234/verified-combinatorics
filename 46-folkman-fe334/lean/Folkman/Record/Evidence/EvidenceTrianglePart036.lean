import Folkman.Record.Evidence.EvidenceTrianglePart032
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block9216 : ∀ i : Fin 256, ok (i+9216) = true := by decide +kernel
private theorem piece9216 (i : Nat) (lo : 9216≤i) (hi : i<9472) : ok i = true := by
  have t := block9216 ⟨i-9216,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block9472 : ∀ i : Fin 256, ok (i+9472) = true := by decide +kernel
private theorem piece9472 (i : Nat) (lo : 9472≤i) (hi : i<9728) : ok i = true := by
  have t := block9472 ⟨i-9472,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block9728 : ∀ i : Fin 256, ok (i+9728) = true := by decide +kernel
private theorem piece9728 (i : Nat) (lo : 9728≤i) (hi : i<9984) : ok i = true := by
  have t := block9728 ⟨i-9728,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block9984 : ∀ i : Fin 256, ok (i+9984) = true := by decide +kernel
private theorem piece9984 (i : Nat) (lo : 9984≤i) (hi : i<10240) : ok i = true := by
  have t := block9984 ⟨i-9984,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart036 (i : Nat) (lo : 9216≤i) (hi : i<10240) : (triTest i) = true := (joinRanges (joinRanges piece9216 piece9472) (joinRanges piece9728 piece9984)) i lo hi
end Folkman.Solution.RoundTwo.Record
