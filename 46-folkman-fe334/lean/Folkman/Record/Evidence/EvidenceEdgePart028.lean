import Folkman.Record.Evidence.EvidenceEdgePart024
import Folkman.Record.Ranges
import Folkman.Record.BaseEdge
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
private theorem block1792 : ∀ i : Fin 64, ok (i+1792) = true := by decide +kernel
private theorem piece1792 (i : Nat) (lo : 1792≤i) (hi : i<1856) : ok i = true := by
  have t := block1792 ⟨i-1792,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1856 : ∀ i : Fin 64, ok (i+1856) = true := by decide +kernel
private theorem piece1856 (i : Nat) (lo : 1856≤i) (hi : i<1920) : ok i = true := by
  have t := block1856 ⟨i-1856,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1920 : ∀ i : Fin 64, ok (i+1920) = true := by decide +kernel
private theorem piece1920 (i : Nat) (lo : 1920≤i) (hi : i<1984) : ok i = true := by
  have t := block1920 ⟨i-1920,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
private theorem block1984 : ∀ i : Fin 64, ok (i+1984) = true := by decide +kernel
private theorem piece1984 (i : Nat) (lo : 1984≤i) (hi : i<2048) : ok i = true := by
  have t := block1984 ⟨i-1984,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using t
theorem EvidenceEdgePart028 (i : Nat) (lo : 1792≤i) (hi : i<2048) : (seedValid i) = true := (joinRanges (joinRanges piece1792 piece1856) (joinRanges piece1920 piece1984)) i lo hi
end Folkman.Solution.RoundTwo.Record
