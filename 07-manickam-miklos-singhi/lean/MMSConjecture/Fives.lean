import MMSConjecture.Size21K5
import MMSConjecture.Size22K5
import MMSConjecture.Size23K5
import MMSConjecture.Size24K5

namespace MMSConjecture

/-- The four finite certificates settle every size for five-element subsets. -/
theorem mms_fives {n : Nat} (hn : 20 ≤ n) : MMSHolds n 5 := by
  apply (mms_window_iff 5 (by decide)).mpr _ n hn
  intro m hl hu
  rcases (show m=21 ∨ m=22 ∨ m=23 ∨ m=24 by omega) with rfl|rfl|rfl|rfl
  · exact size_21_5
  · exact size_22_5
  · exact size_23_5
  · exact size_24_5
end MMSConjecture
