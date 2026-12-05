import Folkman.Record.Evidence.EvidenceTrianglePart068
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
private theorem block18432 : ∀ i : Fin 256, ok (i+18432) = true := by decide +kernel
private theorem piece18432 (i : Nat) (lo : 18432≤i) (hi : i<18688) : ok i = true := by
  have t := block18432 ⟨i-18432,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block18688 : ∀ i : Fin 101, ok (i+18688) = true := by decide +kernel
private theorem piece18688 (i : Nat) (lo : 18688≤i) (hi : i<18789) : ok i = true := by
  have t := block18688 ⟨i-18688,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceTrianglePart072 (i : Nat) (lo : 18432≤i) (hi : i<18789) : (triTest i) = true := (joinRanges piece18432 piece18688) i lo hi
end Folkman.Solution.RoundTwo.Record
