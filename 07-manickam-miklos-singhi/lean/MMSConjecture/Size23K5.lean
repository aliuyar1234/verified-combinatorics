import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_23_5 : MMSHolds 23 5 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) at hsum
  by_cases h4625 : 0 ≤ (w 0+w 5+w 9+w 15+w 20)
  ·
    by_cases h5752 : 0 ≤ (w 0+w 7+w 11+w 14+w 18)
    ·
      by_cases h3141 : 0 ≤ (w 0+w 3+w 9+w 17+w 21)
      ·
        by_cases h2334 : 0 ≤ (w 0+w 2+w 12+w 16+w 22)
        ·
          by_cases h4024 : 0 ≤ (w 0+w 4+w 10+w 17+w 22)
          ·
            by_cases h6180 : 0 ≤ (w 0+w 8+w 12+w 17+w 19)
            ·
              by_cases h4844 : 0 ≤ (w 0+w 5+w 13+w 18+w 22)
              ·
                by_cases h6561 : 0 ≤ (w 0+w 9+w 15+w 19+w 22)
                ·
                  have known0 : ∀ t ∈ ([] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                    simp
                  have neg7314 := forced_negative_fast hs hno [] [0,19,20,21,22] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7314
                  have known1 : ∀ t ∈ ([[0,9,15,19,22]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    subst t
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg10815 := forced_negative_fast hs hno [[0,9,15,19,22]] [1,5,13,16,17] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10815
                  have neg11551 := forced_negative_fast hs hno [[0,9,15,19,22]] [1,7,8,16,18] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11551
                  have neg11681 := forced_negative_fast hs hno [[0,9,15,19,22]] [1,7,10,14,17] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11681
                  have neg11972 := forced_negative_fast hs hno [[0,9,15,19,22]] [1,8,9,13,18] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11972
                  have neg16061 := forced_negative_fast hs hno [[0,9,15,19,22]] [2,6,10,13,15] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16061
                  have neg18615 := forced_negative_fast hs hno [[0,9,15,19,22]] [3,4,9,11,18] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18615
                  have neg18640 := forced_negative_fast hs hno [[0,9,15,19,22]] [3,4,9,14,16] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18640
                  have neg19135 := forced_negative_fast hs hno [[0,9,15,19,22]] [3,5,7,12,17] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19135
                  have neg25659 := forced_negative_fast hs hno [[0,9,15,19,22]] [5,7,8,10,16] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25659
                  let upper : Int :=
                    (230:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
                    (23:Int)*(w 3-w 4) +
                    (69:Int)*(w 7-w 8) +
                    (230:Int)*(w 10-w 11) +
                    (184:Int)*(w 11-w 12) +
                    (92:Int)*(w 13-w 14)
                  let lower : Int :=
                    (230:Int)*(w 0+w 19+w 20+w 21+w 22) +
                    (69:Int)*(w 1+w 5+w 13+w 16+w 17) +
                    (23:Int)*(w 1+w 7+w 8+w 16+w 18) +
                    (115:Int)*(w 1+w 7+w 10+w 14+w 17) +
                    (23:Int)*(w 1+w 8+w 9+w 13+w 18) +
                    (230:Int)*(w 2+w 6+w 10+w 13+w 15) +
                    (184:Int)*(w 3+w 4+w 9+w 11+w 18) +
                    (23:Int)*(w 3+w 4+w 9+w 14+w 16) +
                    (46:Int)*(w 3+w 5+w 7+w 12+w 17) +
                    (115:Int)*(w 5+w 7+w 8+w 10+w 16)
                  have hpos : 0 ≤ upper := by
                    dsimp only [upper]
                    repeat' first
                      | exact Int.mul_nonneg (by decide) hsum
                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                      | apply Int.add_nonneg
                      | decide
                  have n7314 : (w 0+w 19+w 20+w 21+w 22)<0 := by omega
                  have n10815 : (w 1+w 5+w 13+w 16+w 17)<0 := by omega
                  have n11551 : (w 1+w 7+w 8+w 16+w 18)<0 := by omega
                  have n11681 : (w 1+w 7+w 10+w 14+w 17)<0 := by omega
                  have n11972 : (w 1+w 8+w 9+w 13+w 18)<0 := by omega
                  have n16061 : (w 2+w 6+w 10+w 13+w 15)<0 := by omega
                  have n18615 : (w 3+w 4+w 9+w 11+w 18)<0 := by omega
                  have n18640 : (w 3+w 4+w 9+w 14+w 16)<0 := by omega
                  have n19135 : (w 3+w 5+w 7+w 12+w 17)<0 := by omega
                  have n25659 : (w 5+w 7+w 8+w 10+w 16)<0 := by omega
                  have hneg : lower < 0 := by
                    dsimp only [lower]
                    repeat' first
                      | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
                      | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
                      | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
                      | apply Int.add_neg_of_neg_of_nonpos
                  have eq : lower = upper := by dsimp only [lower,upper]; omega
                  exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
                ·
                  have neg6561 : (w 0+w 9+w 15+w 19+w 22) < 0 := Int.lt_of_not_ge h6561
                  have known0 : ∀ t ∈ ([[0,5,13,18,22],[0,8,12,17,19]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg11298 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [1,6,11,16,21] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11298
                  have neg11757 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [1,7,11,17,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11757
                  have neg12149 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [1,8,12,14,21] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12149
                  have neg14852 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [2,4,10,17,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14852
                  have neg14935 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [2,4,12,14,21] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14935
                  have neg15625 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [2,5,12,16,18] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15625
                  have neg16172 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [2,6,12,14,18] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16172
                  have neg16938 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [2,8,11,13,18] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16938
                  have neg19246 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [3,5,8,14,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19246
                  have neg19373 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [3,5,10,12,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19373
                  have neg19388 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [3,5,10,14,18] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19388
                  have neg19947 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [3,6,10,14,17] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19947
                  have neg20394 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [3,7,10,13,17] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20394
                  have neg22298 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [4,5,8,13,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22298
                  have neg23311 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [4,7,8,13,18] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23311
                  have neg23445 := forced_negative_fast hs hno [[0,5,13,18,22],[0,8,12,17,19]] [4,7,10,12,17] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23445
                  let upper : Int :=
                    (230:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0)))))))))))))))))))))))
                  let lower : Int :=
                    (230:Int)*(w 0+w 9+w 15+w 19+w 22) +
                    (161:Int)*(w 1+w 6+w 11+w 16+w 21) +
                    (46:Int)*(w 1+w 7+w 11+w 17+w 20) +
                    (23:Int)*(w 1+w 8+w 12+w 14+w 21) +
                    (46:Int)*(w 2+w 4+w 10+w 17+w 20) +
                    (46:Int)*(w 2+w 4+w 12+w 14+w 21) +
                    (69:Int)*(w 2+w 5+w 12+w 16+w 18) +
                    (46:Int)*(w 2+w 6+w 12+w 14+w 18) +
                    (23:Int)*(w 2+w 8+w 11+w 13+w 18) +
                    (69:Int)*(w 3+w 5+w 8+w 14+w 20) +
                    (23:Int)*(w 3+w 5+w 10+w 12+w 20) +
                    (23:Int)*(w 3+w 5+w 10+w 14+w 18) +
                    (23:Int)*(w 3+w 6+w 10+w 14+w 17) +
                    (92:Int)*(w 3+w 7+w 10+w 13+w 17) +
                    (46:Int)*(w 4+w 5+w 8+w 13+w 20) +
                    (69:Int)*(w 4+w 7+w 8+w 13+w 18) +
                    (23:Int)*(w 4+w 7+w 10+w 12+w 17)
                  have hpos : 0 ≤ upper := by
                    dsimp only [upper]
                    repeat' first
                      | exact Int.mul_nonneg (by decide) hsum
                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                      | apply Int.add_nonneg
                      | decide
                  have n6561 : (w 0+w 9+w 15+w 19+w 22)<0 := by omega
                  have n11298 : (w 1+w 6+w 11+w 16+w 21)<0 := by omega
                  have n11757 : (w 1+w 7+w 11+w 17+w 20)<0 := by omega
                  have n12149 : (w 1+w 8+w 12+w 14+w 21)<0 := by omega
                  have n14852 : (w 2+w 4+w 10+w 17+w 20)<0 := by omega
                  have n14935 : (w 2+w 4+w 12+w 14+w 21)<0 := by omega
                  have n15625 : (w 2+w 5+w 12+w 16+w 18)<0 := by omega
                  have n16172 : (w 2+w 6+w 12+w 14+w 18)<0 := by omega
                  have n16938 : (w 2+w 8+w 11+w 13+w 18)<0 := by omega
                  have n19246 : (w 3+w 5+w 8+w 14+w 20)<0 := by omega
                  have n19373 : (w 3+w 5+w 10+w 12+w 20)<0 := by omega
                  have n19388 : (w 3+w 5+w 10+w 14+w 18)<0 := by omega
                  have n19947 : (w 3+w 6+w 10+w 14+w 17)<0 := by omega
                  have n20394 : (w 3+w 7+w 10+w 13+w 17)<0 := by omega
                  have n22298 : (w 4+w 5+w 8+w 13+w 20)<0 := by omega
                  have n23311 : (w 4+w 7+w 8+w 13+w 18)<0 := by omega
                  have n23445 : (w 4+w 7+w 10+w 12+w 17)<0 := by omega
                  have hneg : lower < 0 := by
                    dsimp only [lower]
                    repeat' first
                      | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
                      | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
                      | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
                      | apply Int.add_neg_of_neg_of_nonpos
                  have eq : lower = upper := by dsimp only [lower,upper]; omega
                  exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
              ·
                have neg4844 : (w 0+w 5+w 13+w 18+w 22) < 0 := Int.lt_of_not_ge h4844
                have known0 : ∀ t ∈ ([[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg12117 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [1,8,11,16,21] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12117
                have known1 : ∀ t ∈ ([[0,4,10,17,22]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  subst t
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg12452 := forced_negative_fast hs hno [[0,4,10,17,22]] [1,9,12,17,20] known1 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12452
                have neg16535 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [2,7,10,15,19] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16535
                have neg16827 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [2,8,9,14,20] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16827
                have known2 : ∀ t ∈ ([[0,2,12,16,22],[0,4,10,17,22],[0,5,9,15,20],[0,8,12,17,19]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg18663 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,5,9,15,20],[0,8,12,17,19]] [3,4,9,17,21] known2 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18663
                have known3 : ∀ t ∈ ([[0,4,10,17,22],[0,8,12,17,19]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg18823 := forced_negative_fast hs hno [[0,4,10,17,22],[0,8,12,17,19]] [3,4,12,16,20] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18823
                have neg19390 := forced_negative_fast hs hno [[0,4,10,17,22],[0,8,12,17,19]] [3,5,10,14,20] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19390
                have neg19883 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [3,6,9,14,19] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19883
                have neg20464 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [3,7,11,15,17] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20464
                have neg22927 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,5,9,15,20],[0,8,12,17,19]] [4,6,9,12,20] known2 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22927
                have neg23107 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,8,12,17,19]] [4,6,12,14,17] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23107
                let upper : Int :=
                  (115:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
                  (23:Int)*(w 5-w 6)
                let lower : Int :=
                  (115:Int)*(w 0+w 5+w 13+w 18+w 22) +
                  (92:Int)*(w 1+w 8+w 11+w 16+w 21) +
                  (23:Int)*(w 1+w 9+w 12+w 17+w 20) +
                  (92:Int)*(w 2+w 7+w 10+w 15+w 19) +
                  (23:Int)*(w 2+w 8+w 9+w 14+w 20) +
                  (23:Int)*(w 3+w 4+w 9+w 17+w 21) +
                  (23:Int)*(w 3+w 4+w 12+w 16+w 20) +
                  (23:Int)*(w 3+w 5+w 10+w 14+w 20) +
                  (23:Int)*(w 3+w 6+w 9+w 14+w 19) +
                  (23:Int)*(w 3+w 7+w 11+w 15+w 17) +
                  (23:Int)*(w 4+w 6+w 9+w 12+w 20) +
                  (46:Int)*(w 4+w 6+w 12+w 14+w 17)
                have hpos : 0 ≤ upper := by
                  dsimp only [upper]
                  repeat' first
                    | exact Int.mul_nonneg (by decide) hsum
                    | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                    | apply Int.add_nonneg
                    | decide
                have n4844 : (w 0+w 5+w 13+w 18+w 22)<0 := by omega
                have n12117 : (w 1+w 8+w 11+w 16+w 21)<0 := by omega
                have n12452 : (w 1+w 9+w 12+w 17+w 20)<0 := by omega
                have n16535 : (w 2+w 7+w 10+w 15+w 19)<0 := by omega
                have n16827 : (w 2+w 8+w 9+w 14+w 20)<0 := by omega
                have n18663 : (w 3+w 4+w 9+w 17+w 21)<0 := by omega
                have n18823 : (w 3+w 4+w 12+w 16+w 20)<0 := by omega
                have n19390 : (w 3+w 5+w 10+w 14+w 20)<0 := by omega
                have n19883 : (w 3+w 6+w 9+w 14+w 19)<0 := by omega
                have n20464 : (w 3+w 7+w 11+w 15+w 17)<0 := by omega
                have n22927 : (w 4+w 6+w 9+w 12+w 20)<0 := by omega
                have n23107 : (w 4+w 6+w 12+w 14+w 17)<0 := by omega
                have hneg : lower < 0 := by
                  dsimp only [lower]
                  repeat' first
                    | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
                    | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
                    | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
                    | apply Int.add_neg_of_neg_of_nonpos
                have eq : lower = upper := by dsimp only [lower,upper]; omega
                exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
            ·
              have neg6180 : (w 0+w 8+w 12+w 17+w 19) < 0 := Int.lt_of_not_ge h6180
              have known0 : ∀ t ∈ ([[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                subst t
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg10829 := forced_negative_fast hs hno [[0,7,11,14,18]] [1,5,13,18,22] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10829
              have known1 : ∀ t ∈ ([[0,2,12,16,22],[0,4,10,17,22]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg11754 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22]] [1,7,11,16,22] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11754
              have known2 : ∀ t ∈ ([[0,4,10,17,22]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                subst t
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg11834 := forced_negative_fast hs hno [[0,4,10,17,22]] [1,7,13,16,21] known2 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11834
              have known3 : ∀ t ∈ ([[0,2,12,16,22],[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg14858 := forced_negative_fast hs hno [[0,2,12,16,22],[0,5,9,15,20],[0,7,11,14,18]] [2,4,10,18,22] known3 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14858
              have known4 : ∀ t ∈ ([[0,4,10,17,22],[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg14949 := forced_negative_fast hs hno [[0,4,10,17,22],[0,5,9,15,20],[0,7,11,14,18]] [2,4,12,16,22] known4 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14949
              have known5 : ∀ t ∈ ([[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg15577 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] [2,5,11,15,21] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15577
              have neg19397 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] [3,5,10,15,20] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19397
              have neg19884 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] [3,6,9,14,20] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19884
              have known6 : ∀ t ∈ ([[0,2,12,16,22],[0,4,10,17,22],[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg21053 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,5,9,15,20],[0,7,11,14,18]] [3,9,10,14,18] known6 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21053
              have neg22936 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] [4,6,9,13,20] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22936
              have neg23015 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22],[0,7,11,14,18]] [4,6,10,15,18] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23015
              have neg23463 := forced_negative_fast hs hno [[0,2,12,16,22],[0,4,10,17,22]] [4,7,10,14,18] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23463
              let upper : Int :=
                (115:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
                (23:Int)*(w 12-w 13)
              let lower : Int :=
                (115:Int)*(w 0+w 8+w 12+w 17+w 19) +
                (23:Int)*(w 1+w 5+w 13+w 18+w 22) +
                (46:Int)*(w 1+w 7+w 11+w 16+w 22) +
                (46:Int)*(w 1+w 7+w 13+w 16+w 21) +
                (23:Int)*(w 2+w 4+w 10+w 18+w 22) +
                (23:Int)*(w 2+w 4+w 12+w 16+w 22) +
                (69:Int)*(w 2+w 5+w 11+w 15+w 21) +
                (23:Int)*(w 3+w 5+w 10+w 15+w 20) +
                (69:Int)*(w 3+w 6+w 9+w 14+w 20) +
                (23:Int)*(w 3+w 9+w 10+w 14+w 18) +
                (23:Int)*(w 4+w 6+w 9+w 13+w 20) +
                (23:Int)*(w 4+w 6+w 10+w 15+w 18) +
                (23:Int)*(w 4+w 7+w 10+w 14+w 18)
              have hpos : 0 ≤ upper := by
                dsimp only [upper]
                repeat' first
                  | exact Int.mul_nonneg (by decide) hsum
                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                  | apply Int.add_nonneg
                  | decide
              have n6180 : (w 0+w 8+w 12+w 17+w 19)<0 := by omega
              have n10829 : (w 1+w 5+w 13+w 18+w 22)<0 := by omega
              have n11754 : (w 1+w 7+w 11+w 16+w 22)<0 := by omega
              have n11834 : (w 1+w 7+w 13+w 16+w 21)<0 := by omega
              have n14858 : (w 2+w 4+w 10+w 18+w 22)<0 := by omega
              have n14949 : (w 2+w 4+w 12+w 16+w 22)<0 := by omega
              have n15577 : (w 2+w 5+w 11+w 15+w 21)<0 := by omega
              have n19397 : (w 3+w 5+w 10+w 15+w 20)<0 := by omega
              have n19884 : (w 3+w 6+w 9+w 14+w 20)<0 := by omega
              have n21053 : (w 3+w 9+w 10+w 14+w 18)<0 := by omega
              have n22936 : (w 4+w 6+w 9+w 13+w 20)<0 := by omega
              have n23015 : (w 4+w 6+w 10+w 15+w 18)<0 := by omega
              have n23463 : (w 4+w 7+w 10+w 14+w 18)<0 := by omega
              have hneg : lower < 0 := by
                dsimp only [lower]
                repeat' first
                  | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
                  | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
                  | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
                  | apply Int.add_neg_of_neg_of_nonpos
              have eq : lower = upper := by dsimp only [lower,upper]; omega
              exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
          ·
            have neg4024 : (w 0+w 4+w 10+w 17+w 22) < 0 := Int.lt_of_not_ge h4024
            have known0 : ∀ t ∈ ([[0,2,12,16,22]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              subst t
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg11388 := forced_negative_fast hs hno [[0,2,12,16,22]] [1,6,13,18,21] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11388
            have known1 : ∀ t ∈ ([[0,2,12,16,22],[0,3,9,17,21]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg12162 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21]] [1,8,12,16,21] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12162
            have known2 : ∀ t ∈ ([[0,2,12,16,22],[0,3,9,17,21],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg15663 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,7,11,14,18]] [2,5,13,16,20] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15663
            have known3 : ∀ t ∈ ([[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg16954 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20]] [2,8,11,15,19] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16954
            have neg17278 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20]] [2,9,12,14,19] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg17278
            have neg19891 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,7,11,14,18]] [3,6,9,15,20] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19891
            have known4 : ∀ t ∈ ([[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg20339 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [3,7,9,14,20] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20339
            have neg20465 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20]] [3,7,11,15,18] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20465
            have neg23398 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [4,7,9,14,19] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23398
            have neg25436 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [5,6,11,13,19] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25436
            have neg25488 := forced_negative_fast hs hno [[0,2,12,16,22],[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [5,6,12,14,18] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25488
            let upper : Int :=
              (115:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
              (23:Int)*(w 4-w 5)
            let lower : Int :=
              (115:Int)*(w 0+w 4+w 10+w 17+w 22) +
              (46:Int)*(w 1+w 6+w 13+w 18+w 21) +
              (69:Int)*(w 1+w 8+w 12+w 16+w 21) +
              (46:Int)*(w 2+w 5+w 13+w 16+w 20) +
              (46:Int)*(w 2+w 8+w 11+w 15+w 19) +
              (23:Int)*(w 2+w 9+w 12+w 14+w 19) +
              (23:Int)*(w 3+w 6+w 9+w 15+w 20) +
              (46:Int)*(w 3+w 7+w 9+w 14+w 20) +
              (46:Int)*(w 3+w 7+w 11+w 15+w 18) +
              (23:Int)*(w 4+w 7+w 9+w 14+w 19) +
              (23:Int)*(w 5+w 6+w 11+w 13+w 19) +
              (23:Int)*(w 5+w 6+w 12+w 14+w 18)
            have hpos : 0 ≤ upper := by
              dsimp only [upper]
              repeat' first
                | exact Int.mul_nonneg (by decide) hsum
                | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                | apply Int.add_nonneg
                | decide
            have n4024 : (w 0+w 4+w 10+w 17+w 22)<0 := by omega
            have n11388 : (w 1+w 6+w 13+w 18+w 21)<0 := by omega
            have n12162 : (w 1+w 8+w 12+w 16+w 21)<0 := by omega
            have n15663 : (w 2+w 5+w 13+w 16+w 20)<0 := by omega
            have n16954 : (w 2+w 8+w 11+w 15+w 19)<0 := by omega
            have n17278 : (w 2+w 9+w 12+w 14+w 19)<0 := by omega
            have n19891 : (w 3+w 6+w 9+w 15+w 20)<0 := by omega
            have n20339 : (w 3+w 7+w 9+w 14+w 20)<0 := by omega
            have n20465 : (w 3+w 7+w 11+w 15+w 18)<0 := by omega
            have n23398 : (w 4+w 7+w 9+w 14+w 19)<0 := by omega
            have n25436 : (w 5+w 6+w 11+w 13+w 19)<0 := by omega
            have n25488 : (w 5+w 6+w 12+w 14+w 18)<0 := by omega
            have hneg : lower < 0 := by
              dsimp only [lower]
              repeat' first
                | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
                | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
                | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
                | apply Int.add_neg_of_neg_of_nonpos
            have eq : lower = upper := by dsimp only [lower,upper]; omega
            exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
        ·
          have neg2334 : (w 0+w 2+w 12+w 16+w 22) < 0 := Int.lt_of_not_ge h2334
          have known0 : ∀ t ∈ ([] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
            simp
          have neg11839 := forced_negative_fast hs hno [] [1,7,13,17,21] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11839
          have neg12126 := forced_negative_fast hs hno [] [1,8,11,18,21] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12126
          have neg12492 := forced_negative_fast hs hno [] [1,9,13,18,20] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12492
          have known1 : ∀ t ∈ ([[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg19343 := forced_negative_fast hs hno [[0,7,11,14,18]] [3,5,9,17,21] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19343
          have known2 : ∀ t ∈ ([[0,3,9,17,21],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg19408 := forced_negative_fast hs hno [[0,3,9,17,21],[0,7,11,14,18]] [3,5,10,17,20] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19408
          have neg20346 := forced_negative_fast hs hno [[0,3,9,17,21],[0,7,11,14,18]] [3,7,9,15,20] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20346
          have known3 : ∀ t ∈ ([[0,3,9,17,21],[0,5,9,15,20]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg20829 := forced_negative_fast hs hno [[0,3,9,17,21],[0,5,9,15,20]] [3,8,11,15,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20829
          have neg23016 := forced_negative_fast hs hno [[0,3,9,17,21],[0,7,11,14,18]] [4,6,10,15,19] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23016
          have known4 : ∀ t ∈ ([[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg23057 := forced_negative_fast hs hno [[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [4,6,11,13,20] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23057
          have neg23064 := forced_negative_fast hs hno [[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [4,6,11,14,19] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23064
          have neg26142 := forced_negative_fast hs hno [[0,3,9,17,21],[0,5,9,15,20],[0,7,11,14,18]] [5,8,9,14,19] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg26142
          have neg26207 := forced_negative_fast hs hno [[0,3,9,17,21],[0,5,9,15,20]] [5,8,10,14,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg26207
          let upper : Int :=
            (115:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0)))))))))))))))))))))))
          let lower : Int :=
            (115:Int)*(w 0+w 2+w 12+w 16+w 22) +
            (69:Int)*(w 1+w 7+w 13+w 17+w 21) +
            (23:Int)*(w 1+w 8+w 11+w 18+w 21) +
            (23:Int)*(w 1+w 9+w 13+w 18+w 20) +
            (23:Int)*(w 3+w 5+w 9+w 17+w 21) +
            (23:Int)*(w 3+w 5+w 10+w 17+w 20) +
            (46:Int)*(w 3+w 7+w 9+w 15+w 20) +
            (23:Int)*(w 3+w 8+w 11+w 15+w 18) +
            (46:Int)*(w 4+w 6+w 10+w 15+w 19) +
            (23:Int)*(w 4+w 6+w 11+w 13+w 20) +
            (46:Int)*(w 4+w 6+w 11+w 14+w 19) +
            (23:Int)*(w 5+w 8+w 9+w 14+w 19) +
            (46:Int)*(w 5+w 8+w 10+w 14+w 18)
          have hpos : 0 ≤ upper := by
            dsimp only [upper]
            repeat' first
              | exact Int.mul_nonneg (by decide) hsum
              | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
              | apply Int.add_nonneg
              | decide
          have n2334 : (w 0+w 2+w 12+w 16+w 22)<0 := by omega
          have n11839 : (w 1+w 7+w 13+w 17+w 21)<0 := by omega
          have n12126 : (w 1+w 8+w 11+w 18+w 21)<0 := by omega
          have n12492 : (w 1+w 9+w 13+w 18+w 20)<0 := by omega
          have n19343 : (w 3+w 5+w 9+w 17+w 21)<0 := by omega
          have n19408 : (w 3+w 5+w 10+w 17+w 20)<0 := by omega
          have n20346 : (w 3+w 7+w 9+w 15+w 20)<0 := by omega
          have n20829 : (w 3+w 8+w 11+w 15+w 18)<0 := by omega
          have n23016 : (w 4+w 6+w 10+w 15+w 19)<0 := by omega
          have n23057 : (w 4+w 6+w 11+w 13+w 20)<0 := by omega
          have n23064 : (w 4+w 6+w 11+w 14+w 19)<0 := by omega
          have n26142 : (w 5+w 8+w 9+w 14+w 19)<0 := by omega
          have n26207 : (w 5+w 8+w 10+w 14+w 18)<0 := by omega
          have hneg : lower < 0 := by
            dsimp only [lower]
            repeat' first
              | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
              | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
              | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
              | apply Int.add_neg_of_neg_of_nonpos
          have eq : lower = upper := by dsimp only [lower,upper]; omega
          exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
      ·
        have neg3141 : (w 0+w 3+w 9+w 17+w 21) < 0 := Int.lt_of_not_ge h3141
        have known0 : ∀ t ∈ ([] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
          simp
        have neg11408 := forced_negative_fast hs hno [] [1,6,14,16,22] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11408
        have neg12193 := forced_negative_fast hs hno [] [1,8,13,15,22] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12193
        have known1 : ∀ t ∈ ([[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg16187 := forced_negative_fast hs hno [[0,7,11,14,18]] [2,6,12,16,20] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16187
        have neg16672 := forced_negative_fast hs hno [] [2,7,13,15,20] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16672
        have known2 : ∀ t ∈ ([[0,5,9,15,20]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg20466 := forced_negative_fast hs hno [[0,5,9,15,20]] [3,7,11,15,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20466
        have known3 : ∀ t ∈ ([[0,5,9,15,20],[0,7,11,14,18]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg23157 := forced_negative_fast hs hno [[0,5,9,15,20],[0,7,11,14,18]] [4,6,13,16,18] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23157
        have neg24161 := forced_negative_fast hs hno [[0,5,9,15,20]] [4,9,11,13,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24161
        have neg24388 := forced_negative_fast hs hno [[0,5,9,15,20]] [4,10,11,14,18] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24388
        have neg25844 := forced_negative_fast hs hno [[0,5,9,15,20],[0,7,11,14,18]] [5,7,10,14,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25844
        have neg25936 := forced_negative_fast hs hno [[0,5,9,15,20],[0,7,11,14,18]] [5,7,12,13,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25936
        have neg26262 := forced_negative_fast hs hno [[0,5,9,15,20]] [5,8,11,14,18] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg26262
        let upper : Int :=
          (345:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
          (138:Int)*(w 0-w 1) +
          (253:Int)*(w 3-w 4) +
          (184:Int)*(w 9-w 10) +
          (138:Int)*(w 17-w 18) +
          (138:Int)*(w 21-w 22)
        let lower : Int :=
          (483:Int)*(w 0+w 3+w 9+w 17+w 21) +
          (23:Int)*(w 1+w 6+w 14+w 16+w 22) +
          (184:Int)*(w 1+w 8+w 13+w 15+w 22) +
          (299:Int)*(w 2+w 6+w 12+w 16+w 20) +
          (46:Int)*(w 2+w 7+w 13+w 15+w 20) +
          (115:Int)*(w 3+w 7+w 11+w 15+w 19) +
          (23:Int)*(w 4+w 6+w 13+w 16+w 18) +
          (46:Int)*(w 4+w 9+w 11+w 13+w 19) +
          (23:Int)*(w 4+w 10+w 11+w 14+w 18) +
          (138:Int)*(w 5+w 7+w 10+w 14+w 19) +
          (46:Int)*(w 5+w 7+w 12+w 13+w 19) +
          (161:Int)*(w 5+w 8+w 11+w 14+w 18)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n3141 : (w 0+w 3+w 9+w 17+w 21)<0 := by omega
        have n11408 : (w 1+w 6+w 14+w 16+w 22)<0 := by omega
        have n12193 : (w 1+w 8+w 13+w 15+w 22)<0 := by omega
        have n16187 : (w 2+w 6+w 12+w 16+w 20)<0 := by omega
        have n16672 : (w 2+w 7+w 13+w 15+w 20)<0 := by omega
        have n20466 : (w 3+w 7+w 11+w 15+w 19)<0 := by omega
        have n23157 : (w 4+w 6+w 13+w 16+w 18)<0 := by omega
        have n24161 : (w 4+w 9+w 11+w 13+w 19)<0 := by omega
        have n24388 : (w 4+w 10+w 11+w 14+w 18)<0 := by omega
        have n25844 : (w 5+w 7+w 10+w 14+w 19)<0 := by omega
        have n25936 : (w 5+w 7+w 12+w 13+w 19)<0 := by omega
        have n26262 : (w 5+w 8+w 11+w 14+w 18)<0 := by omega
        have hneg : lower < 0 := by
          dsimp only [lower]
          repeat' first
            | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
            | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
            | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
            | apply Int.add_neg_of_neg_of_nonpos
        have eq : lower = upper := by dsimp only [lower,upper]; omega
        exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
    ·
      have neg5752 : (w 0+w 7+w 11+w 14+w 18) < 0 := Int.lt_of_not_ge h5752
      have known0 : ∀ t ∈ ([] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
        simp
      have neg12167 := forced_negative_fast hs hno [] [1,8,12,17,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12167
      have known1 : ∀ t ∈ ([[0,5,9,15,20]] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg14954 := forced_negative_fast hs hno [[0,5,9,15,20]] [2,4,12,17,22] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14954
      have neg15475 := forced_negative_fast hs hno [] [2,5,9,19,22] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15475
      have neg16192 := forced_negative_fast hs hno [] [2,6,12,17,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16192
      have neg19409 := forced_negative_fast hs hno [] [3,5,10,17,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19409
      have neg19898 := forced_negative_fast hs hno [] [3,6,9,16,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19898
      have neg19963 := forced_negative_fast hs hno [] [3,6,10,16,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19963
      have neg22464 := forced_negative_fast hs hno [] [4,5,10,16,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22464
      have neg22513 := forced_negative_fast hs hno [] [4,5,11,15,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22513
      have neg23393 := forced_negative_fast hs hno [] [4,7,9,13,22] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23393
      let upper : Int :=
        (115:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
        (92:Int)*(w 0-w 1) +
        (115:Int)*(w 7-w 8) +
        (23:Int)*(w 8-w 9) +
        (115:Int)*(w 11-w 12) +
        (92:Int)*(w 12-w 13) +
        (92:Int)*(w 14-w 15) +
        (92:Int)*(w 18-w 19) +
        (23:Int)*(w 19-w 20)
      let lower : Int :=
        (207:Int)*(w 0+w 7+w 11+w 14+w 18) +
        (23:Int)*(w 1+w 8+w 12+w 17+w 21) +
        (46:Int)*(w 2+w 4+w 12+w 17+w 22) +
        (46:Int)*(w 2+w 5+w 9+w 19+w 22) +
        (23:Int)*(w 2+w 6+w 12+w 17+w 20) +
        (23:Int)*(w 3+w 5+w 10+w 17+w 21) +
        (23:Int)*(w 3+w 6+w 9+w 16+w 21) +
        (69:Int)*(w 3+w 6+w 10+w 16+w 20) +
        (23:Int)*(w 4+w 5+w 10+w 16+w 21) +
        (23:Int)*(w 4+w 5+w 11+w 15+w 21) +
        (23:Int)*(w 4+w 7+w 9+w 13+w 22)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n5752 : (w 0+w 7+w 11+w 14+w 18)<0 := by omega
      have n12167 : (w 1+w 8+w 12+w 17+w 21)<0 := by omega
      have n14954 : (w 2+w 4+w 12+w 17+w 22)<0 := by omega
      have n15475 : (w 2+w 5+w 9+w 19+w 22)<0 := by omega
      have n16192 : (w 2+w 6+w 12+w 17+w 20)<0 := by omega
      have n19409 : (w 3+w 5+w 10+w 17+w 21)<0 := by omega
      have n19898 : (w 3+w 6+w 9+w 16+w 21)<0 := by omega
      have n19963 : (w 3+w 6+w 10+w 16+w 20)<0 := by omega
      have n22464 : (w 4+w 5+w 10+w 16+w 21)<0 := by omega
      have n22513 : (w 4+w 5+w 11+w 15+w 21)<0 := by omega
      have n23393 : (w 4+w 7+w 9+w 13+w 22)<0 := by omega
      have hneg : lower < 0 := by
        dsimp only [lower]
        repeat' first
          | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
          | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
          | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
          | apply Int.add_neg_of_neg_of_nonpos
      have eq : lower = upper := by dsimp only [lower,upper]; omega
      exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)
  ·
    have neg4625 : (w 0+w 5+w 9+w 15+w 20) < 0 := Int.lt_of_not_ge h4625
    have known0 : ∀ t ∈ ([] : List (List (Fin 23))), 0 ≤ subsetSum w t := by
      simp
    have neg11308 := forced_negative_fast hs hno [] [1,6,11,18,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11308
    have neg14958 := forced_negative_fast hs hno [] [2,4,12,18,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14958
    have neg16586 := forced_negative_fast hs hno [] [2,7,11,14,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16586
    have neg16630 := forced_negative_fast hs hno [] [2,7,12,14,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16630
    have neg16682 := forced_negative_fast hs hno [] [2,7,13,17,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16682
    have neg17010 := forced_negative_fast hs hno [] [2,8,12,17,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg17010
    have neg18785 := forced_negative_fast hs hno [] [3,4,11,17,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18785
    have neg20399 := forced_negative_fast hs hno [] [3,7,10,13,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20399
    have neg20406 := forced_negative_fast hs hno [] [3,7,10,14,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20406
    have neg20916 := forced_negative_fast hs hno [] [3,8,13,16,18] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20916
    have neg23564 := forced_negative_fast hs hno [] [4,7,12,14,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23564
    have neg23883 := forced_negative_fast hs hno [] [4,8,11,14,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23883
    have neg24634 := forced_negative_fast hs hno [] [4,11,13,14,18] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24634
    let upper : Int :=
      (230:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + 0))))))))))))))))))))))) +
      (161:Int)*(w 0-w 1) +
      (161:Int)*(w 5-w 6) +
      (161:Int)*(w 9-w 10) +
      (23:Int)*(w 12-w 13) +
      (161:Int)*(w 15-w 16) +
      (23:Int)*(w 16-w 17) +
      (161:Int)*(w 20-w 21)
    let lower : Int :=
      (391:Int)*(w 0+w 5+w 9+w 15+w 20) +
      (69:Int)*(w 1+w 6+w 11+w 18+w 22) +
      (23:Int)*(w 2+w 4+w 12+w 18+w 22) +
      (23:Int)*(w 2+w 7+w 11+w 14+w 22) +
      (46:Int)*(w 2+w 7+w 12+w 14+w 21) +
      (23:Int)*(w 2+w 7+w 13+w 17+w 19) +
      (115:Int)*(w 2+w 8+w 12+w 17+w 19) +
      (69:Int)*(w 3+w 4+w 11+w 17+w 22) +
      (46:Int)*(w 3+w 7+w 10+w 13+w 22) +
      (23:Int)*(w 3+w 7+w 10+w 14+w 21) +
      (92:Int)*(w 3+w 8+w 13+w 16+w 18) +
      (69:Int)*(w 4+w 7+w 12+w 14+w 19) +
      (23:Int)*(w 4+w 8+w 11+w 14+w 19) +
      (46:Int)*(w 4+w 11+w 13+w 14+w 18)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n4625 : (w 0+w 5+w 9+w 15+w 20)<0 := by omega
    have n11308 : (w 1+w 6+w 11+w 18+w 22)<0 := by omega
    have n14958 : (w 2+w 4+w 12+w 18+w 22)<0 := by omega
    have n16586 : (w 2+w 7+w 11+w 14+w 22)<0 := by omega
    have n16630 : (w 2+w 7+w 12+w 14+w 21)<0 := by omega
    have n16682 : (w 2+w 7+w 13+w 17+w 19)<0 := by omega
    have n17010 : (w 2+w 8+w 12+w 17+w 19)<0 := by omega
    have n18785 : (w 3+w 4+w 11+w 17+w 22)<0 := by omega
    have n20399 : (w 3+w 7+w 10+w 13+w 22)<0 := by omega
    have n20406 : (w 3+w 7+w 10+w 14+w 21)<0 := by omega
    have n20916 : (w 3+w 8+w 13+w 16+w 18)<0 := by omega
    have n23564 : (w 4+w 7+w 12+w 14+w 19)<0 := by omega
    have n23883 : (w 4+w 8+w 11+w 14+w 19)<0 := by omega
    have n24634 : (w 4+w 11+w 13+w 14+w 18)<0 := by omega
    have hneg : lower < 0 := by
      dsimp only [lower]
      repeat' first
        | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)
        | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)
        | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))
        | apply Int.add_neg_of_neg_of_nonpos
    have eq : lower = upper := by dsimp only [lower,upper]; omega
    exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)

end MMSConjecture
