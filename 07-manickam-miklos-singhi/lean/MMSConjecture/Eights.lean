import MMSConjecture.Size33K8
import MMSConjecture.Size34K8
import MMSConjecture.Size35K8
import MMSConjecture.Size36K8
import MMSConjecture.Size37K8
import MMSConjecture.Size38K8
import MMSConjecture.Size39K8
import MMSConjecture.Support33K8

namespace MMSConjecture

theorem mms_eights_even {n : Nat} (hn : 32≤n) (he : 2 ∣ n) : MMSHolds n 8 := by
  obtain ⟨m,rfl⟩ := he
  exact mms_scale (d:=2) (n:=m) (k:=4) (by decide) (by decide) (by omega) (mms_fours (by omega))

/-- Every nonnegative-total weighting has the MMS count for eight-element subsets once n ≥ 32. -/
theorem mms_eights : MMS_k8 := by
  apply mms_k8_iff.mpr
  intro n hl hu
  rcases (show n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact size_33_8
  · exact size_34_8
  · exact size_35_8
  · exact size_36_8
  · exact size_37_8
  · exact size_38_8
  · exact size_39_8

end MMSConjecture
