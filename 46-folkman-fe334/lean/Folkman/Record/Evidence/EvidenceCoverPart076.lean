import Folkman.Record.Evidence.EvidenceCoverPart072
import Folkman.Record.Ranges
import Folkman.Record.GraphEvidence
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
private theorem block38912 : ∀ i : Fin 512, ok (i+38912) = true := by decide +kernel
private theorem piece38912 (i : Nat) (lo : 38912≤i) (hi : i<39424) : ok i = true := by
  have t := block38912 ⟨i-38912,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block39424 : ∀ i : Fin 512, ok (i+39424) = true := by decide +kernel
private theorem piece39424 (i : Nat) (lo : 39424≤i) (hi : i<39936) : ok i = true := by
  have t := block39424 ⟨i-39424,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block39936 : ∀ i : Fin 512, ok (i+39936) = true := by decide +kernel
private theorem piece39936 (i : Nat) (lo : 39936≤i) (hi : i<40448) : ok i = true := by
  have t := block39936 ⟨i-39936,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block40448 : ∀ i : Fin 512, ok (i+40448) = true := by decide +kernel
private theorem piece40448 (i : Nat) (lo : 40448≤i) (hi : i<40960) : ok i = true := by
  have t := block40448 ⟨i-40448,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceCoverPart076 (i : Nat) (lo : 38912≤i) (hi : i<40960) : (found i) = true := (joinRanges (joinRanges piece38912 piece39424) (joinRanges piece39936 piece40448)) i lo hi
end Folkman.Solution.RoundTwo.Record
