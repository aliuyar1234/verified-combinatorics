import Folkman.Record.Evidence.EvidenceCoverPart032
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block18432 : ∀ i : Fin 512, ok (i+18432) = true := by decide +kernel
private theorem piece18432 (i : Nat) (lo : 18432≤i) (hi : i<18944) : ok i = true := by
  have t := block18432 ⟨i-18432,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block18944 : ∀ i : Fin 512, ok (i+18944) = true := by decide +kernel
private theorem piece18944 (i : Nat) (lo : 18944≤i) (hi : i<19456) : ok i = true := by
  have t := block18944 ⟨i-18944,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block19456 : ∀ i : Fin 512, ok (i+19456) = true := by decide +kernel
private theorem piece19456 (i : Nat) (lo : 19456≤i) (hi : i<19968) : ok i = true := by
  have t := block19456 ⟨i-19456,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block19968 : ∀ i : Fin 512, ok (i+19968) = true := by decide +kernel
private theorem piece19968 (i : Nat) (lo : 19968≤i) (hi : i<20480) : ok i = true := by
  have t := block19968 ⟨i-19968,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart036 (i : Nat) (lo : 18432≤i) (hi : i<20480) : (found i) = true := (joinRanges (joinRanges piece18432 piece18944) (joinRanges piece19456 piece19968)) i lo hi
end Folkman.Solution.RoundTwo.Record
