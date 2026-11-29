namespace TuranK4Minus.CheckSpan

def Span (test : Nat → Bool) (a b : Nat) := ∀ i, a ≤ i → i < b → test i = true

def run (test : Nat → Bool) (start count : Nat) := (List.range count).all fun i => test (start+i)

theorem sound {f a n} (h : run f a n = true) : Span f a (a+n) := by
  intro i lo hi
  have ok := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using ok

theorem join {f a b c} (left : Span f a b) (right : Span f b c) : Span f a c := by
  intro i lo hi
  by_cases h : i<b
  · exact left i lo h
  · exact right i (by omega) hi

end TuranK4Minus.CheckSpan
