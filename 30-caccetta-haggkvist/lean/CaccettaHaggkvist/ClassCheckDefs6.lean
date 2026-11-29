import CaccettaHaggkvist.RecordGate6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def scoreRows (start count : Nat) :=
  everyNat count (fun j => decide (recordGate (tables.rep 6 (start+j)) < 0))

theorem scoreRows_spec {start count} (h : scoreRows start count = true)
    (i : Nat) (lo : start ≤ i) (hi : i < start+count) : recordGate (tables.rep 6 i) < 0 := by
  have h₁ := of_decide_eq_true (everyNat_spec h (i-start) (by omega))
  simpa [Nat.add_sub_of_le lo] using h₁

end CaccettaHaggkvist.Canon6
