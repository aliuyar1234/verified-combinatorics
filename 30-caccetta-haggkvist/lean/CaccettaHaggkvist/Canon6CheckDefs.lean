import CaccettaHaggkvist.Canon6Tables

namespace CaccettaHaggkvist.Canon6

def rows (k start count : Nat) : Bool :=
  (List.range count).all fun i => (List.range (3^k)).all (step tables k (start+i))

theorem rows_spec {k start count} (h : rows k start count = true) (i e : Nat)
    (lo : start ≤ i) (hi : i < start+count) (he : e < 3^k) : step tables k i e = true := by
  have hm : i-start ∈ List.range count := List.mem_range.mpr (by omega)
  have r := List.all_eq_true.mp h _ hm
  have s := List.all_eq_true.mp r _ (List.mem_range.mpr he)
  simpa [Nat.add_sub_of_le lo] using s

end CaccettaHaggkvist.Canon6
