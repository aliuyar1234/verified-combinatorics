import MMSConjecture.Size17K4
import MMSConjecture.Size18K4
import MMSConjecture.Size19K4

namespace MMSConjecture

/-- The three finite certificates settle every size for four-element subsets. -/
theorem mms_fours {n : Nat} (hn : 16 ≤ n) : MMSHolds n 4 := by
  apply (mms_window_iff 4 (by decide)).mpr _ n hn
  intro m hl hu
  rcases (show m=17 ∨ m=18 ∨ m=19 by omega) with rfl|rfl|rfl
  · exact size_17_4
  · exact size_18_4
  · exact size_19_4

end MMSConjecture
