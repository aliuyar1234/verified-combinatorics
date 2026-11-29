import MMSConjecture.PoolFinish
import MMSConjecture.SignMix33P5Lift
import MMSConjecture.SignMix33P6Lift
import MMSConjecture.SignMix33P7Lift
import MMSConjecture.SignMix33P8Lift
import MMSConjecture.SignMix33P9Lift
import MMSConjecture.SignMix33P10Lift
import MMSConjecture.SignMix33P23Lift
import MMSConjecture.SignMix33P24Lift
import MMSConjecture.SignMix33P25Lift
import MMSConjecture.SignMix33P26Lift
import MMSConjecture.SignMix33P27Lift
import MMSConjecture.SignMix33P28Lift

namespace MMSConjecture

/-- At size 33, the two outer ranges of positive-entry counts suffice for MMS. -/
theorem size_33_8_outer_support (w : Fin 33 → Int) (ht : 0 ≤ totalSum w)
    (outer : (List.finRange 33).countP (fun i => decide (0 < w i)) ≤ 10 ∨
      23 ≤ (List.finRange 33).countP (fun i => decide (0 < w i))) :
    binom 32 7 ≤ nonnegKSubsetCount 8 w := by
  let p := (List.finRange 33).countP (fun i => decide (0 < w i))
  change p ≤ 10 ∨ 23 ≤ p at outer
  by_cases small : p ≤ 4
  · exact mms_sparse_positive w (by decide) (by decide) ht (show p*8≤33 by omega)
  by_cases large : 29 ≤ p
  · have threshold : binom 32 7 ≤ binom 29 8 := by decide +kernel
    exact Nat.le_trans threshold (Nat.le_trans (binom_mono large 8) (PoolSignGeometry.positive_subset_bound w 8))
  have cases : p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 := by omega
  rcases cases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact SignMixN33P5.checked w ht hp
  · exact SignMixN33P6.checked w ht hp
  · exact SignMixN33P7.checked w ht hp
  · exact SignMixN33P8.checked w ht hp
  · exact SignMixN33P9.checked w ht hp
  · exact SignMixN33P10.checked w ht hp
  · exact SignMixN33P23.checked w ht hp
  · exact SignMixN33P24.checked w ht hp
  · exact SignMixN33P25.checked w ht hp
  · exact SignMixN33P26.checked w ht hp
  · exact SignMixN33P27.checked w ht hp
  · exact SignMixN33P28.checked w ht hp

end MMSConjecture
