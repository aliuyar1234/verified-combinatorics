import MMSConjecture.Size25K6
import MMSConjecture.Size26K6
import MMSConjecture.Size27K6
import MMSConjecture.Size28K6
import MMSConjecture.Size29K6

namespace MMSConjecture

theorem mms_sixes {n : Nat} (hn : 24≤n) : MMSHolds n 6 := by
  apply (mms_window_iff 6 (by decide)).mpr _ n hn
  intro m hl hu
  rcases (show m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact size_25_6
  · exact size_26_6
  · exact size_27_6
  · exact size_28_6
  · exact size_29_6

end MMSConjecture
