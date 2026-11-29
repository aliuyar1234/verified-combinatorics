import CaccettaHaggkvist.LinearLanes6
import CaccettaHaggkvist.LaneLookupBase6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Flag6Data
def tagOK (h : Nat) := fiveIndex h == 0 ||
  (decide (fiveIndex h - 1 < 317) && repCode5 (fiveIndex h-1) == h)

def linearRows (start size : Nat) :=
  everyNat size (fun j => everyNat 243 (fun e => decide
    (linearCache (start+j) e = linAt (repCode5 (start+j)) e)))

theorem linearRows_spec {start size} (h : linearRows start size = true)
    (i e : Nat) (lo : start ≤ i) (hi : i < start+size) (he : e < 243) :
    linearCache i e = linAt (repCode5 i) e := by
  have h₁ := everyNat_spec h (i-start) (by omega)
  have h₂ := of_decide_eq_true (everyNat_spec h₁ e he)
  simpa [Nat.add_sub_of_le lo] using h₂

end CaccettaHaggkvist.Canon6
