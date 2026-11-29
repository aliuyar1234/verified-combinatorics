import MMSConjecture.QuadraticOmission
import MMSConjecture.Fives
import MMSConjecture.Sixes
import MMSConjecture.Sevens
import MMSConjecture.Eights

namespace MMSConjecture

/-- Every positive subset size satisfies MMS for all list sizes at least three times its square. -/
theorem mms_quadratic_three : MMS_QuadBound 3 := by
  intro k n hk hn
  by_cases h : 9≤k
  · exact mms_quadratic_three_of_nine_le h hn
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mms_one (by omega)
  · exact mms_pairs (by omega)
  · exact mms_triples (by omega)
  · exact mms_fours (by omega)
  · exact mms_fives (by omega)
  · exact mms_sixes (by omega)
  · exact mms_sevens (by omega)
  · exact mms_eights n (by omega)

end MMSConjecture
