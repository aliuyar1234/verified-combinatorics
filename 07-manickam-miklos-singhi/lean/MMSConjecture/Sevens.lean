import MMSConjecture.Size29K7
import MMSConjecture.Size30K7
import MMSConjecture.Size31K7
import MMSConjecture.Size32K7
import MMSConjecture.Size33K7
import MMSConjecture.Size34K7

namespace MMSConjecture

theorem mms_sevens {n : Nat} (hn : 28 ≤ n) : MMSHolds n 7 := by
  apply (mms_window_iff 7 (by decide)).mpr _ n hn
  intro m hl hu
  rcases (show m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact size_29_7
  · exact size_30_7
  · exact size_31_7
  · exact size_32_7
  · exact size_33_7
  · exact size_34_7

end MMSConjecture
