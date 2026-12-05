import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block0 : ∀ i : Fin 64, ok (i+0) = true := by decide +kernel
private theorem piece0 (i : Nat) (lo : 0≤i) (hi : i<64) : ok i = true := by
  have t := block0 ⟨i-0,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block64 : ∀ i : Fin 64, ok (i+64) = true := by decide +kernel
private theorem piece64 (i : Nat) (lo : 64≤i) (hi : i<128) : ok i = true := by
  have t := block64 ⟨i-64,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block128 : ∀ i : Fin 64, ok (i+128) = true := by decide +kernel
private theorem piece128 (i : Nat) (lo : 128≤i) (hi : i<192) : ok i = true := by
  have t := block128 ⟨i-128,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block192 : ∀ i : Fin 64, ok (i+192) = true := by decide +kernel
private theorem piece192 (i : Nat) (lo : 192≤i) (hi : i<256) : ok i = true := by
  have t := block192 ⟨i-192,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart000 (i : Nat) (lo : 0≤i) (hi : i<256) : (seedValid i) = true := (joinRanges (joinRanges piece0 piece64) (joinRanges piece128 piece192)) i lo hi
end Folkman.Solution.RoundTwo.Record
