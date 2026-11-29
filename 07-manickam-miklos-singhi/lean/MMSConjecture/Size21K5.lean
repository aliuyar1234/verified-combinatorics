import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_21_5 : MMSHolds 21 5 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) at hsum
  by_cases h2836 : 0 ≤ (w 0+w 4+w 9+w 13+w 18)
  ·
    by_cases h3691 : 0 ≤ (w 0+w 6+w 10+w 12+w 16)
    ·
      by_cases h1553 : 0 ≤ (w 0+w 2+w 8+w 15+w 19)
      ·
        by_cases h2624 : 0 ≤ (w 0+w 4+w 6+w 11+w 20)
        ·
          by_cases h2922 : 0 ≤ (w 0+w 4+w 11+w 14+w 17)
          ·
            by_cases h878 : 0 ≤ (w 0+w 1+w 11+w 16+w 20)
            ·
              by_cases h2793 : 0 ≤ (w 0+w 4+w 8+w 15+w 19)
              ·
                by_cases h3940 : 0 ≤ (w 0+w 7+w 9+w 13+w 17)
                ·
                  by_cases h1613 : 0 ≤ (w 0+w 2+w 9+w 16+w 20)
                  ·
                    by_cases h2959 : 0 ≤ (w 0+w 4+w 12+w 16+w 17)
                    ·
                      by_cases h3238 : 0 ≤ (w 0+w 5+w 8+w 13+w 20)
                      ·
                        by_cases h932 : 0 ≤ (w 0+w 1+w 13+w 18+w 20)
                        ·
                          by_cases h4247 : 0 ≤ (w 0+w 8+w 11+w 14+w 17)
                          ·
                            by_cases h4034 : 0 ≤ (w 0+w 7+w 11+w 15+w 19)
                            ·
                              by_cases h4067 : 0 ≤ (w 0+w 7+w 12+w 16+w 20)
                              ·
                                by_cases h4613 : 0 ≤ (w 0+w 10+w 14+w 18+w 20)
                                ·
                                  have known0 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                    simp
                                  have neg4844 := forced_negative_fast hs hno [] [0,17,18,19,20] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg4844
                                  have known1 : ∀ t ∈ ([[0,10,14,18,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                    subst t
                                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                  have neg6594 := forced_negative_fast hs hno [[0,10,14,18,20]] [1,4,7,14,15] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg6594
                                  have neg7384 := forced_negative_fast hs hno [[0,10,14,18,20]] [1,6,7,10,16] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7384
                                  have neg8391 := forced_negative_fast hs hno [[0,10,14,18,20]] [1,10,11,12,13] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8391
                                  have neg9081 := forced_negative_fast hs hno [[0,10,14,18,20]] [2,3,7,12,15] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9081
                                  have neg9201 := forced_negative_fast hs hno [[0,10,14,18,20]] [2,3,9,12,14] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9201
                                  have neg11865 := forced_negative_fast hs hno [[0,10,14,18,20]] [3,4,5,14,15] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11865
                                  have neg12011 := forced_negative_fast hs hno [[0,10,14,18,20]] [3,4,7,11,13] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12011
                                  have neg16347 := forced_negative_fast hs hno [[0,10,14,18,20]] [5,7,8,9,12] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16347
                                  let upper : Int :=
                                    (525:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                                    (399:Int)*(w 1-w 2) +
                                    (42:Int)*(w 5-w 6) +
                                    (42:Int)*(w 6-w 7) +
                                    (525:Int)*(w 7-w 8) +
                                    (231:Int)*(w 8-w 9) +
                                    (273:Int)*(w 10-w 11) +
                                    (84:Int)*(w 11-w 12) +
                                    (189:Int)*(w 12-w 13)
                                  let lower : Int :=
                                    (525:Int)*(w 0+w 17+w 18+w 19+w 20) +
                                    (126:Int)*(w 1+w 4+w 7+w 14+w 15) +
                                    (525:Int)*(w 1+w 6+w 7+w 10+w 16) +
                                    (273:Int)*(w 1+w 10+w 11+w 12+w 13) +
                                    (63:Int)*(w 2+w 3+w 7+w 12+w 15) +
                                    (63:Int)*(w 2+w 3+w 9+w 12+w 14) +
                                    (336:Int)*(w 3+w 4+w 5+w 14+w 15) +
                                    (63:Int)*(w 3+w 4+w 7+w 11+w 13) +
                                    (231:Int)*(w 5+w 7+w 8+w 9+w 12)
                                  have hpos : 0 ≤ upper := by
                                    dsimp only [upper]
                                    repeat' first
                                      | exact Int.mul_nonneg (by decide) hsum
                                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                                      | apply Int.add_nonneg
                                      | decide
                                  have n4844 : (w 0+w 17+w 18+w 19+w 20)<0 := by omega
                                  have n6594 : (w 1+w 4+w 7+w 14+w 15)<0 := by omega
                                  have n7384 : (w 1+w 6+w 7+w 10+w 16)<0 := by omega
                                  have n8391 : (w 1+w 10+w 11+w 12+w 13)<0 := by omega
                                  have n9081 : (w 2+w 3+w 7+w 12+w 15)<0 := by omega
                                  have n9201 : (w 2+w 3+w 9+w 12+w 14)<0 := by omega
                                  have n11865 : (w 3+w 4+w 5+w 14+w 15)<0 := by omega
                                  have n12011 : (w 3+w 4+w 7+w 11+w 13)<0 := by omega
                                  have n16347 : (w 5+w 7+w 8+w 9+w 12)<0 := by omega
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
                                  have neg4613 : (w 0+w 10+w 14+w 18+w 20) < 0 := Int.lt_of_not_ge h4613
                                  have known0 : ∀ t ∈ ([[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                    rcases ht with rfl|rfl|rfl
                                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                  have neg6769 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [1,4,10,15,19] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg6769
                                  have known1 : ∀ t ∈ ([[0,1,13,18,20],[0,7,12,16,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                    rcases ht with rfl|rfl
                                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                  have neg7532 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20]] [1,6,9,13,19] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7532
                                  have neg7622 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [1,6,11,15,17] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7622
                                  have neg9652 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [2,4,7,13,19] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9652
                                  have neg9711 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20]] [2,4,8,12,19] known1 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9711
                                  have neg9731 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [2,4,8,16,17] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9731
                                  have neg10225 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [2,5,9,13,16] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10225
                                  have neg10534 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [2,6,8,13,16] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10534
                                  have neg12478 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [3,5,7,12,17] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12478
                                  have neg12590 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [3,5,9,11,16] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12590
                                  have neg13192 := forced_negative_fast hs hno [[0,1,13,18,20],[0,7,12,16,20],[0,8,11,14,17]] [3,7,8,12,15] known0 (by simp) (by decide)
                                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13192
                                  let upper : Int :=
                                    (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                                    (21:Int)*(w 3-w 4) +
                                    (21:Int)*(w 10-w 11)
                                  let lower : Int :=
                                    (105:Int)*(w 0+w 10+w 14+w 18+w 20) +
                                    (21:Int)*(w 1+w 4+w 10+w 15+w 19) +
                                    (42:Int)*(w 1+w 6+w 9+w 13+w 19) +
                                    (42:Int)*(w 1+w 6+w 11+w 15+w 17) +
                                    (21:Int)*(w 2+w 4+w 7+w 13+w 19) +
                                    (21:Int)*(w 2+w 4+w 8+w 12+w 19) +
                                    (21:Int)*(w 2+w 4+w 8+w 16+w 17) +
                                    (21:Int)*(w 2+w 5+w 9+w 13+w 16) +
                                    (21:Int)*(w 2+w 6+w 8+w 13+w 16) +
                                    (42:Int)*(w 3+w 5+w 7+w 12+w 17) +
                                    (42:Int)*(w 3+w 5+w 9+w 11+w 16) +
                                    (42:Int)*(w 3+w 7+w 8+w 12+w 15)
                                  have hpos : 0 ≤ upper := by
                                    dsimp only [upper]
                                    repeat' first
                                      | exact Int.mul_nonneg (by decide) hsum
                                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                                      | apply Int.add_nonneg
                                      | decide
                                  have n4613 : (w 0+w 10+w 14+w 18+w 20)<0 := by omega
                                  have n6769 : (w 1+w 4+w 10+w 15+w 19)<0 := by omega
                                  have n7532 : (w 1+w 6+w 9+w 13+w 19)<0 := by omega
                                  have n7622 : (w 1+w 6+w 11+w 15+w 17)<0 := by omega
                                  have n9652 : (w 2+w 4+w 7+w 13+w 19)<0 := by omega
                                  have n9711 : (w 2+w 4+w 8+w 12+w 19)<0 := by omega
                                  have n9731 : (w 2+w 4+w 8+w 16+w 17)<0 := by omega
                                  have n10225 : (w 2+w 5+w 9+w 13+w 16)<0 := by omega
                                  have n10534 : (w 2+w 6+w 8+w 13+w 16)<0 := by omega
                                  have n12478 : (w 3+w 5+w 7+w 12+w 17)<0 := by omega
                                  have n12590 : (w 3+w 5+w 9+w 11+w 16)<0 := by omega
                                  have n13192 : (w 3+w 7+w 8+w 12+w 15)<0 := by omega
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
                                have neg4067 : (w 0+w 7+w 12+w 16+w 20) < 0 := Int.lt_of_not_ge h4067
                                have known0 : ∀ t ∈ ([[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                  rcases ht with rfl|rfl|rfl|rfl|rfl
                                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                have neg7588 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [1,6,10,15,19] known0 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7588
                                have neg7619 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [1,6,11,14,19] known0 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7619
                                have neg7909 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [1,7,11,15,18] known0 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7909
                                have known1 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                have neg9773 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [2,4,9,13,19] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9773
                                have known2 : ∀ t ∈ ([[0,1,13,18,20],[0,5,8,13,20],[0,7,11,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                  rcases ht with rfl|rfl|rfl
                                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                have neg10227 := forced_negative_fast hs hno [[0,1,13,18,20],[0,5,8,13,20],[0,7,11,15,19]] [2,5,9,13,18] known2 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10227
                                have neg10232 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [2,5,9,14,17] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10232
                                have neg10271 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [2,5,10,13,17] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10271
                                have neg12103 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [3,4,8,14,18] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12103
                                have neg12162 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [3,4,9,15,17] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12162
                                have neg12592 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [3,5,9,11,18] known0 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12592
                                have known3 : ∀ t ∈ ([[0,1,13,18,20],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                  rcases ht with rfl|rfl|rfl|rfl
                                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                                have neg13299 := forced_negative_fast hs hno [[0,1,13,18,20],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [3,7,10,13,15] known3 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13299
                                have neg14720 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,11,15,19],[0,8,11,14,17]] [4,6,8,11,17] known1 (by simp) (by decide)
                                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14720
                                let upper : Int :=
                                  (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                                  (42:Int)*(w 7-w 8)
                                let lower : Int :=
                                  (105:Int)*(w 0+w 7+w 12+w 16+w 20) +
                                  (42:Int)*(w 1+w 6+w 10+w 15+w 19) +
                                  (42:Int)*(w 1+w 6+w 11+w 14+w 19) +
                                  (21:Int)*(w 1+w 7+w 11+w 15+w 18) +
                                  (21:Int)*(w 2+w 4+w 9+w 13+w 19) +
                                  (21:Int)*(w 2+w 5+w 9+w 13+w 18) +
                                  (21:Int)*(w 2+w 5+w 9+w 14+w 17) +
                                  (42:Int)*(w 2+w 5+w 10+w 13+w 17) +
                                  (42:Int)*(w 3+w 4+w 8+w 14+w 18) +
                                  (21:Int)*(w 3+w 4+w 9+w 15+w 17) +
                                  (21:Int)*(w 3+w 5+w 9+w 11+w 18) +
                                  (21:Int)*(w 3+w 7+w 10+w 13+w 15) +
                                  (21:Int)*(w 4+w 6+w 8+w 11+w 17)
                                have hpos : 0 ≤ upper := by
                                  dsimp only [upper]
                                  repeat' first
                                    | exact Int.mul_nonneg (by decide) hsum
                                    | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                                    | apply Int.add_nonneg
                                    | decide
                                have n4067 : (w 0+w 7+w 12+w 16+w 20)<0 := by omega
                                have n7588 : (w 1+w 6+w 10+w 15+w 19)<0 := by omega
                                have n7619 : (w 1+w 6+w 11+w 14+w 19)<0 := by omega
                                have n7909 : (w 1+w 7+w 11+w 15+w 18)<0 := by omega
                                have n9773 : (w 2+w 4+w 9+w 13+w 19)<0 := by omega
                                have n10227 : (w 2+w 5+w 9+w 13+w 18)<0 := by omega
                                have n10232 : (w 2+w 5+w 9+w 14+w 17)<0 := by omega
                                have n10271 : (w 2+w 5+w 10+w 13+w 17)<0 := by omega
                                have n12103 : (w 3+w 4+w 8+w 14+w 18)<0 := by omega
                                have n12162 : (w 3+w 4+w 9+w 15+w 17)<0 := by omega
                                have n12592 : (w 3+w 5+w 9+w 11+w 18)<0 := by omega
                                have n13299 : (w 3+w 7+w 10+w 13+w 15)<0 := by omega
                                have n14720 : (w 4+w 6+w 8+w 11+w 17)<0 := by omega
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
                              have neg4034 : (w 0+w 7+w 11+w 15+w 19) < 0 := Int.lt_of_not_ge h4034
                              have known0 : ∀ t ∈ ([[0,1,13,18,20],[0,5,8,13,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg6838 := forced_negative_fast hs hno [[0,1,13,18,20],[0,5,8,13,20],[0,8,11,14,17]] [1,4,12,16,20] known0 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg6838
                              have known1 : ∀ t ∈ ([[0,1,13,18,20],[0,4,12,16,17],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg7584 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,8,11,14,17]] [1,6,10,14,20] known1 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7584
                              have known2 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg7655 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,8,11,14,17]] [1,6,12,16,18] known2 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7655
                              have known3 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg8097 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [1,8,10,16,18] known3 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8097
                              have neg10187 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [2,5,8,16,18] known3 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10187
                              have known4 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg10542 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [2,6,8,14,18] known4 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10542
                              have neg10591 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,8,11,14,17]] [2,6,9,13,18] known2 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10591
                              have neg10629 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [2,6,10,12,18] known4 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10629
                              have neg10882 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [2,7,9,14,17] known4 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10882
                              have neg10921 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,8,11,14,17]] [2,7,10,13,17] known2 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10921
                              have known5 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                                rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                              have neg11146 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [2,8,10,14,16] known5 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11146
                              have neg12099 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [3,4,8,13,20] known4 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12099
                              have neg12203 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [3,4,10,14,18] known4 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12203
                              have neg12606 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [3,5,9,13,17] known3 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12606
                              have neg14365 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [4,5,8,12,18] known5 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14365
                              have neg14728 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,8,11,14,17]] [4,6,8,12,17] known3 (by simp) (by decide)
                              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14728
                              let upper : Int :=
                                (630:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                                (105:Int)*(w 7-w 8)
                              let lower : Int :=
                                (630:Int)*(w 0+w 7+w 11+w 15+w 19) +
                                (336:Int)*(w 1+w 4+w 12+w 16+w 20) +
                                (231:Int)*(w 1+w 6+w 10+w 14+w 20) +
                                (42:Int)*(w 1+w 6+w 12+w 16+w 18) +
                                (21:Int)*(w 1+w 8+w 10+w 16+w 18) +
                                (105:Int)*(w 2+w 5+w 8+w 16+w 18) +
                                (84:Int)*(w 2+w 6+w 8+w 14+w 18) +
                                (84:Int)*(w 2+w 6+w 9+w 13+w 18) +
                                (126:Int)*(w 2+w 6+w 10+w 12+w 18) +
                                (84:Int)*(w 2+w 7+w 9+w 14+w 17) +
                                (21:Int)*(w 2+w 7+w 10+w 13+w 17) +
                                (126:Int)*(w 2+w 8+w 10+w 14+w 16) +
                                (63:Int)*(w 3+w 4+w 8+w 13+w 20) +
                                (105:Int)*(w 3+w 4+w 10+w 14+w 18) +
                                (462:Int)*(w 3+w 5+w 9+w 13+w 17) +
                                (63:Int)*(w 4+w 5+w 8+w 12+w 18) +
                                (63:Int)*(w 4+w 6+w 8+w 12+w 17)
                              have hpos : 0 ≤ upper := by
                                dsimp only [upper]
                                repeat' first
                                  | exact Int.mul_nonneg (by decide) hsum
                                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                                  | apply Int.add_nonneg
                                  | decide
                              have n4034 : (w 0+w 7+w 11+w 15+w 19)<0 := by omega
                              have n6838 : (w 1+w 4+w 12+w 16+w 20)<0 := by omega
                              have n7584 : (w 1+w 6+w 10+w 14+w 20)<0 := by omega
                              have n7655 : (w 1+w 6+w 12+w 16+w 18)<0 := by omega
                              have n8097 : (w 1+w 8+w 10+w 16+w 18)<0 := by omega
                              have n10187 : (w 2+w 5+w 8+w 16+w 18)<0 := by omega
                              have n10542 : (w 2+w 6+w 8+w 14+w 18)<0 := by omega
                              have n10591 : (w 2+w 6+w 9+w 13+w 18)<0 := by omega
                              have n10629 : (w 2+w 6+w 10+w 12+w 18)<0 := by omega
                              have n10882 : (w 2+w 7+w 9+w 14+w 17)<0 := by omega
                              have n10921 : (w 2+w 7+w 10+w 13+w 17)<0 := by omega
                              have n11146 : (w 2+w 8+w 10+w 14+w 16)<0 := by omega
                              have n12099 : (w 3+w 4+w 8+w 13+w 20)<0 := by omega
                              have n12203 : (w 3+w 4+w 10+w 14+w 18)<0 := by omega
                              have n12606 : (w 3+w 5+w 9+w 13+w 17)<0 := by omega
                              have n14365 : (w 4+w 5+w 8+w 12+w 18)<0 := by omega
                              have n14728 : (w 4+w 6+w 8+w 12+w 17)<0 := by omega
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
                            have neg4247 : (w 0+w 8+w 11+w 14+w 17) < 0 := Int.lt_of_not_ge h4247
                            have known0 : ∀ t ∈ ([[0,1,13,18,20],[0,4,12,16,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg7229 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,7,9,13,17]] [1,5,10,16,20] known0 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7229
                            have known1 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg7292 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,5,8,13,20],[0,7,9,13,17]] [1,5,12,16,19] known1 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7292
                            have known2 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg7592 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [1,6,10,16,19] known2 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7592
                            have known3 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg7937 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20]] [1,7,12,15,18] known3 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7937
                            have known4 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg9780 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] [2,4,9,14,20] known4 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9780
                            have known5 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg9788 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] [2,4,9,16,19] known5 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9788
                            have known6 : ∀ t ∈ ([[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg9829 := forced_negative_fast hs hno [[0,1,13,18,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [2,4,10,15,19] known6 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9829
                            have known7 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg10636 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20]] [2,6,10,13,18] known7 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10636
                            have known8 : ∀ t ∈ ([[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                              rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                            have neg12488 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] [3,5,7,13,20] known8 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12488
                            have neg12964 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20]] [3,6,9,12,18] known7 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12964
                            have neg14789 := forced_negative_fast hs hno [[0,1,13,18,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,12,16,17],[0,5,8,13,20],[0,6,10,12,16],[0,7,9,13,17]] [4,6,9,13,16] known8 (by simp) (by decide)
                            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14789
                            let upper : Int :=
                              (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                              (21:Int)*(w 14-w 15)
                            let lower : Int :=
                              (105:Int)*(w 0+w 8+w 11+w 14+w 17) +
                              (21:Int)*(w 1+w 5+w 10+w 16+w 20) +
                              (21:Int)*(w 1+w 5+w 12+w 16+w 19) +
                              (21:Int)*(w 1+w 6+w 10+w 16+w 19) +
                              (42:Int)*(w 1+w 7+w 12+w 15+w 18) +
                              (21:Int)*(w 2+w 4+w 9+w 14+w 20) +
                              (21:Int)*(w 2+w 4+w 9+w 16+w 19) +
                              (42:Int)*(w 2+w 4+w 10+w 15+w 19) +
                              (21:Int)*(w 2+w 6+w 10+w 13+w 18) +
                              (63:Int)*(w 3+w 5+w 7+w 13+w 20) +
                              (42:Int)*(w 3+w 6+w 9+w 12+w 18) +
                              (21:Int)*(w 4+w 6+w 9+w 13+w 16)
                            have hpos : 0 ≤ upper := by
                              dsimp only [upper]
                              repeat' first
                                | exact Int.mul_nonneg (by decide) hsum
                                | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                                | apply Int.add_nonneg
                                | decide
                            have n4247 : (w 0+w 8+w 11+w 14+w 17)<0 := by omega
                            have n7229 : (w 1+w 5+w 10+w 16+w 20)<0 := by omega
                            have n7292 : (w 1+w 5+w 12+w 16+w 19)<0 := by omega
                            have n7592 : (w 1+w 6+w 10+w 16+w 19)<0 := by omega
                            have n7937 : (w 1+w 7+w 12+w 15+w 18)<0 := by omega
                            have n9780 : (w 2+w 4+w 9+w 14+w 20)<0 := by omega
                            have n9788 : (w 2+w 4+w 9+w 16+w 19)<0 := by omega
                            have n9829 : (w 2+w 4+w 10+w 15+w 19)<0 := by omega
                            have n10636 : (w 2+w 6+w 10+w 13+w 18)<0 := by omega
                            have n12488 : (w 3+w 5+w 7+w 13+w 20)<0 := by omega
                            have n12964 : (w 3+w 6+w 9+w 12+w 18)<0 := by omega
                            have n14789 : (w 4+w 6+w 9+w 13+w 16)<0 := by omega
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
                          have neg932 : (w 0+w 1+w 13+w 18+w 20) < 0 := Int.lt_of_not_ge h932
                          have known0 : ∀ t ∈ ([[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                            rcases ht with rfl|rfl|rfl|rfl
                            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                          have neg10234 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [2,5,9,14,19] known0 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10234
                          have known1 : ∀ t ∈ ([[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                            rcases ht with rfl|rfl|rfl|rfl|rfl
                            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                          have neg10646 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [2,6,10,15,17] known1 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10646
                          have neg10677 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [2,6,11,14,17] known0 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10677
                          have known2 : ∀ t ∈ ([[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                            rcases ht with rfl|rfl|rfl|rfl
                            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                          have neg11187 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20]] [2,8,11,15,16] known2 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11187
                          have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                            rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                          have neg12617 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [3,5,9,15,17] known3 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12617
                          have neg12910 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [3,6,8,12,19] known0 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12910
                          have neg13020 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [3,6,10,14,16] known3 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13020
                          have neg15008 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [4,7,8,11,19] known0 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15008
                          have neg15113 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [4,7,10,12,16] known1 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15113
                          have neg15161 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [4,7,11,14,15] known0 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15161
                          have neg16646 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,5,8,13,20],[0,7,9,13,17]] [5,8,9,11,17] known3 (by simp) (by decide)
                          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16646
                          let upper : Int :=
                            (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0)))))))))))))))))))))
                          let lower : Int :=
                            (105:Int)*(w 0+w 1+w 13+w 18+w 20) +
                            (42:Int)*(w 2+w 5+w 9+w 14+w 19) +
                            (21:Int)*(w 2+w 6+w 10+w 15+w 17) +
                            (21:Int)*(w 2+w 6+w 11+w 14+w 17) +
                            (21:Int)*(w 2+w 8+w 11+w 15+w 16) +
                            (42:Int)*(w 3+w 5+w 9+w 15+w 17) +
                            (42:Int)*(w 3+w 6+w 8+w 12+w 19) +
                            (21:Int)*(w 3+w 6+w 10+w 14+w 16) +
                            (21:Int)*(w 4+w 7+w 8+w 11+w 19) +
                            (63:Int)*(w 4+w 7+w 10+w 12+w 16) +
                            (21:Int)*(w 4+w 7+w 11+w 14+w 15) +
                            (21:Int)*(w 5+w 8+w 9+w 11+w 17)
                          have hpos : 0 ≤ upper := by
                            dsimp only [upper]
                            repeat' first
                              | exact Int.mul_nonneg (by decide) hsum
                              | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                              | apply Int.add_nonneg
                              | decide
                          have n932 : (w 0+w 1+w 13+w 18+w 20)<0 := by omega
                          have n10234 : (w 2+w 5+w 9+w 14+w 19)<0 := by omega
                          have n10646 : (w 2+w 6+w 10+w 15+w 17)<0 := by omega
                          have n10677 : (w 2+w 6+w 11+w 14+w 17)<0 := by omega
                          have n11187 : (w 2+w 8+w 11+w 15+w 16)<0 := by omega
                          have n12617 : (w 3+w 5+w 9+w 15+w 17)<0 := by omega
                          have n12910 : (w 3+w 6+w 8+w 12+w 19)<0 := by omega
                          have n13020 : (w 3+w 6+w 10+w 14+w 16)<0 := by omega
                          have n15008 : (w 4+w 7+w 8+w 11+w 19)<0 := by omega
                          have n15113 : (w 4+w 7+w 10+w 12+w 16)<0 := by omega
                          have n15161 : (w 4+w 7+w 11+w 14+w 15)<0 := by omega
                          have n16646 : (w 5+w 8+w 9+w 11+w 17)<0 := by omega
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
                        have neg3238 : (w 0+w 5+w 8+w 13+w 20) < 0 := Int.lt_of_not_ge h3238
                        have known0 : ∀ t ∈ ([[0,2,9,16,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg7628 := forced_negative_fast hs hno [[0,2,9,16,20],[0,7,9,13,17]] [1,6,11,16,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7628
                        have known1 : ∀ t ∈ ([[0,2,9,16,20],[0,4,6,11,20],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg7652 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,6,11,20],[0,7,9,13,17]] [1,6,12,15,19] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7652
                        have known2 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,12,16,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg7933 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,12,16,17]] [1,7,12,14,19] known2 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7933
                        have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg7941 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19]] [1,7,12,16,18] known3 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7941
                        have neg8157 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19]] [1,8,12,15,18] known3 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8157
                        have known4 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,12,16,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg9833 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,12,16,17],[0,7,9,13,17]] [2,4,10,16,19] known4 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9833
                        have known5 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg10597 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] [2,6,9,14,18] known5 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10597
                        have known6 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg10927 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17]] [2,7,10,14,17] known6 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10927
                        have known7 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg11091 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] [2,8,9,12,19] known7 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11091
                        have known8 : ∀ t ∈ ([[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg11375 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] [2,9,12,14,16] known8 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11375
                        have known9 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,12,16,17],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg12244 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,12,16,17],[0,6,10,12,16],[0,7,9,13,17]] [3,4,11,15,18] known9 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12244
                        have known10 : ∀ t ∈ ([[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg12976 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17]] [3,6,9,14,17] known10 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12976
                        have neg13025 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] [3,6,10,15,16] known5 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13025
                        have neg13294 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17],[0,7,9,13,17]] [3,7,10,12,17] known7 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13294
                        have neg15069 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,12,16,17]] [4,7,9,12,17] known10 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15069
                        let upper : Int :=
                          (315:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                          (105:Int)*(w 8-w 9)
                        let lower : Int :=
                          (315:Int)*(w 0+w 5+w 8+w 13+w 20) +
                          (147:Int)*(w 1+w 6+w 11+w 16+w 19) +
                          (21:Int)*(w 1+w 6+w 12+w 15+w 19) +
                          (42:Int)*(w 1+w 7+w 12+w 14+w 19) +
                          (21:Int)*(w 1+w 7+w 12+w 16+w 18) +
                          (84:Int)*(w 1+w 8+w 12+w 15+w 18) +
                          (84:Int)*(w 2+w 4+w 10+w 16+w 19) +
                          (42:Int)*(w 2+w 6+w 9+w 14+w 18) +
                          (147:Int)*(w 2+w 7+w 10+w 14+w 17) +
                          (21:Int)*(w 2+w 8+w 9+w 12+w 19) +
                          (21:Int)*(w 2+w 9+w 12+w 14+w 16) +
                          (168:Int)*(w 3+w 4+w 11+w 15+w 18) +
                          (63:Int)*(w 3+w 6+w 9+w 14+w 17) +
                          (42:Int)*(w 3+w 6+w 10+w 15+w 16) +
                          (42:Int)*(w 3+w 7+w 10+w 12+w 17) +
                          (63:Int)*(w 4+w 7+w 9+w 12+w 17)
                        have hpos : 0 ≤ upper := by
                          dsimp only [upper]
                          repeat' first
                            | exact Int.mul_nonneg (by decide) hsum
                            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                            | apply Int.add_nonneg
                            | decide
                        have n3238 : (w 0+w 5+w 8+w 13+w 20)<0 := by omega
                        have n7628 : (w 1+w 6+w 11+w 16+w 19)<0 := by omega
                        have n7652 : (w 1+w 6+w 12+w 15+w 19)<0 := by omega
                        have n7933 : (w 1+w 7+w 12+w 14+w 19)<0 := by omega
                        have n7941 : (w 1+w 7+w 12+w 16+w 18)<0 := by omega
                        have n8157 : (w 1+w 8+w 12+w 15+w 18)<0 := by omega
                        have n9833 : (w 2+w 4+w 10+w 16+w 19)<0 := by omega
                        have n10597 : (w 2+w 6+w 9+w 14+w 18)<0 := by omega
                        have n10927 : (w 2+w 7+w 10+w 14+w 17)<0 := by omega
                        have n11091 : (w 2+w 8+w 9+w 12+w 19)<0 := by omega
                        have n11375 : (w 2+w 9+w 12+w 14+w 16)<0 := by omega
                        have n12244 : (w 3+w 4+w 11+w 15+w 18)<0 := by omega
                        have n12976 : (w 3+w 6+w 9+w 14+w 17)<0 := by omega
                        have n13025 : (w 3+w 6+w 10+w 15+w 16)<0 := by omega
                        have n13294 : (w 3+w 7+w 10+w 12+w 17)<0 := by omega
                        have n15069 : (w 4+w 7+w 9+w 12+w 17)<0 := by omega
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
                      have neg2959 : (w 0+w 4+w 12+w 16+w 17) < 0 := Int.lt_of_not_ge h2959
                      have known0 : ∀ t ∈ ([[0,1,11,16,20],[0,4,11,14,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg7589 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,11,14,17],[0,7,9,13,17]] [1,6,10,15,20] known0 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7589
                      have known1 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg7870 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,4,11,14,17]] [1,7,10,14,20] known1 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7870
                      have known2 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg8094 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,11,14,17]] [1,8,10,15,19] known2 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8094
                      have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg10234 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,6,10,12,16],[0,7,9,13,17]] [2,5,9,14,19] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10234
                      have known4 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg10314 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16],[0,7,9,13,17]] [2,5,11,14,18] known4 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10314
                      have known5 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg10672 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,8,15,19],[0,7,9,13,17]] [2,6,11,13,18] known5 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10672
                      have known6 : ∀ t ∈ ([[0,2,9,16,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg12958 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [3,6,9,11,20] known6 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12958
                      have known7 : ∀ t ∈ ([[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg13202 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [3,7,8,13,18] known7 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13202
                      have neg13243 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,9,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [3,7,9,11,19] known7 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13243
                      have neg16740 := forced_negative_fast hs hno [[0,2,9,16,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [5,8,11,13,15] known6 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16740
                      let upper : Int :=
                        (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0)))))))))))))))))))))
                      let lower : Int :=
                        (105:Int)*(w 0+w 4+w 12+w 16+w 17) +
                        (63:Int)*(w 1+w 6+w 10+w 15+w 20) +
                        (21:Int)*(w 1+w 7+w 10+w 14+w 20) +
                        (21:Int)*(w 1+w 8+w 10+w 15+w 19) +
                        (63:Int)*(w 2+w 5+w 9+w 14+w 19) +
                        (21:Int)*(w 2+w 5+w 11+w 14+w 18) +
                        (21:Int)*(w 2+w 6+w 11+w 13+w 18) +
                        (21:Int)*(w 3+w 6+w 9+w 11+w 20) +
                        (63:Int)*(w 3+w 7+w 8+w 13+w 18) +
                        (21:Int)*(w 3+w 7+w 9+w 11+w 19) +
                        (21:Int)*(w 5+w 8+w 11+w 13+w 15)
                      have hpos : 0 ≤ upper := by
                        dsimp only [upper]
                        repeat' first
                          | exact Int.mul_nonneg (by decide) hsum
                          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                          | apply Int.add_nonneg
                          | decide
                      have n2959 : (w 0+w 4+w 12+w 16+w 17)<0 := by omega
                      have n7589 : (w 1+w 6+w 10+w 15+w 20)<0 := by omega
                      have n7870 : (w 1+w 7+w 10+w 14+w 20)<0 := by omega
                      have n8094 : (w 1+w 8+w 10+w 15+w 19)<0 := by omega
                      have n10234 : (w 2+w 5+w 9+w 14+w 19)<0 := by omega
                      have n10314 : (w 2+w 5+w 11+w 14+w 18)<0 := by omega
                      have n10672 : (w 2+w 6+w 11+w 13+w 18)<0 := by omega
                      have n12958 : (w 3+w 6+w 9+w 11+w 20)<0 := by omega
                      have n13202 : (w 3+w 7+w 8+w 13+w 18)<0 := by omega
                      have n13243 : (w 3+w 7+w 9+w 11+w 19)<0 := by omega
                      have n16740 : (w 5+w 8+w 11+w 13+w 15)<0 := by omega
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
                    have neg1613 : (w 0+w 2+w 9+w 16+w 20) < 0 := Int.lt_of_not_ge h1613
                    have known0 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg7910 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20]] [1,7,11,15,19] known0 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7910
                    have known1 : ∀ t ∈ ([[0,1,11,16,20],[0,4,8,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg8153 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,8,15,19]] [1,8,12,14,19] known1 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8153
                    have known2 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg12652 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [3,5,10,13,18] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12652
                    have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,4,8,15,19],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg12721 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,8,15,19],[0,7,9,13,17]] [3,5,12,14,17] known3 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12721
                    have neg12922 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [3,6,8,14,18] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12922
                    have known4 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,11,14,17],[0,7,9,13,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg13015 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,9,13,18],[0,4,11,14,17],[0,7,9,13,17]] [3,6,10,13,17] known4 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13015
                    have neg14477 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [4,5,10,14,17] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14477
                    have neg14736 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [4,6,8,13,18] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14736
                    have neg14864 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [4,6,11,12,17] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14864
                    have neg15027 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [4,7,8,14,17] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15027
                    have neg16740 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [5,8,11,13,15] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16740
                    have neg17711 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,7,9,13,17]] [6,8,10,14,15] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg17711
                    let upper : Int :=
                      (210:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                      (63:Int)*(w 11-w 12)
                    let lower : Int :=
                      (210:Int)*(w 0+w 2+w 9+w 16+w 20) +
                      (168:Int)*(w 1+w 7+w 11+w 15+w 19) +
                      (42:Int)*(w 1+w 8+w 12+w 14+w 19) +
                      (126:Int)*(w 3+w 5+w 10+w 13+w 18) +
                      (21:Int)*(w 3+w 5+w 12+w 14+w 17) +
                      (42:Int)*(w 3+w 6+w 8+w 14+w 18) +
                      (21:Int)*(w 3+w 6+w 10+w 13+w 17) +
                      (42:Int)*(w 4+w 5+w 10+w 14+w 17) +
                      (42:Int)*(w 4+w 6+w 8+w 13+w 18) +
                      (84:Int)*(w 4+w 6+w 11+w 12+w 17) +
                      (42:Int)*(w 4+w 7+w 8+w 14+w 17) +
                      (21:Int)*(w 5+w 8+w 11+w 13+w 15) +
                      (21:Int)*(w 6+w 8+w 10+w 14+w 15)
                    have hpos : 0 ≤ upper := by
                      dsimp only [upper]
                      repeat' first
                        | exact Int.mul_nonneg (by decide) hsum
                        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                        | apply Int.add_nonneg
                        | decide
                    have n1613 : (w 0+w 2+w 9+w 16+w 20)<0 := by omega
                    have n7910 : (w 1+w 7+w 11+w 15+w 19)<0 := by omega
                    have n8153 : (w 1+w 8+w 12+w 14+w 19)<0 := by omega
                    have n12652 : (w 3+w 5+w 10+w 13+w 18)<0 := by omega
                    have n12721 : (w 3+w 5+w 12+w 14+w 17)<0 := by omega
                    have n12922 : (w 3+w 6+w 8+w 14+w 18)<0 := by omega
                    have n13015 : (w 3+w 6+w 10+w 13+w 17)<0 := by omega
                    have n14477 : (w 4+w 5+w 10+w 14+w 17)<0 := by omega
                    have n14736 : (w 4+w 6+w 8+w 13+w 18)<0 := by omega
                    have n14864 : (w 4+w 6+w 11+w 12+w 17)<0 := by omega
                    have n15027 : (w 4+w 7+w 8+w 14+w 17)<0 := by omega
                    have n16740 : (w 5+w 8+w 11+w 13+w 15)<0 := by omega
                    have n17711 : (w 6+w 8+w 10+w 14+w 15)<0 := by omega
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
                  have neg3940 : (w 0+w 7+w 9+w 13+w 17) < 0 := Int.lt_of_not_ge h3940
                  have known0 : ∀ t ∈ ([[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    subst t
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg7265 := forced_negative_fast hs hno [[0,6,10,12,16]] [1,5,11,16,20] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7265
                  have known1 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    simp
                  have neg7625 := forced_negative_fast hs hno [] [1,6,11,15,20] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7625
                  have neg7656 := forced_negative_fast hs hno [] [1,6,12,16,19] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7656
                  have known2 : ∀ t ∈ ([[0,1,11,16,20],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg9830 := forced_negative_fast hs hno [[0,1,11,16,20],[0,6,10,12,16]] [2,4,10,15,20] known2 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9830
                  have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg10279 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16]] [2,5,10,14,19] known3 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10279
                  have neg10319 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16]] [2,5,11,15,18] known3 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10319
                  have known4 : ∀ t ∈ ([[0,1,11,16,20],[0,4,11,14,17],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg12114 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,11,14,17],[0,6,10,12,16]] [3,4,8,16,20] known4 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12114
                  have neg12268 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,6,10,12,16]] [3,4,12,14,19] known3 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12268
                  have known5 : ∀ t ∈ ([[0,1,11,16,20],[0,4,8,15,19],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg13045 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,8,15,19],[0,4,11,14,17]] [3,6,11,12,18] known5 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13045
                  have known6 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg13089 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17]] [3,6,12,15,16] known6 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13089
                  have known7 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg14730 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,8,15,19],[0,4,11,14,17],[0,6,10,12,16]] [4,6,8,12,19] known7 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14730
                  let upper : Int :=
                    (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                    (42:Int)*(w 0-w 1) +
                    (42:Int)*(w 7-w 8) +
                    (42:Int)*(w 9-w 10) +
                    (42:Int)*(w 13-w 14) +
                    (42:Int)*(w 17-w 18)
                  let lower : Int :=
                    (147:Int)*(w 0+w 7+w 9+w 13+w 17) +
                    (21:Int)*(w 1+w 5+w 11+w 16+w 20) +
                    (21:Int)*(w 1+w 6+w 11+w 15+w 20) +
                    (21:Int)*(w 1+w 6+w 12+w 16+w 19) +
                    (21:Int)*(w 2+w 4+w 10+w 15+w 20) +
                    (42:Int)*(w 2+w 5+w 10+w 14+w 19) +
                    (42:Int)*(w 2+w 5+w 11+w 15+w 18) +
                    (42:Int)*(w 3+w 4+w 8+w 16+w 20) +
                    (21:Int)*(w 3+w 4+w 12+w 14+w 19) +
                    (21:Int)*(w 3+w 6+w 11+w 12+w 18) +
                    (21:Int)*(w 3+w 6+w 12+w 15+w 16) +
                    (21:Int)*(w 4+w 6+w 8+w 12+w 19)
                  have hpos : 0 ≤ upper := by
                    dsimp only [upper]
                    repeat' first
                      | exact Int.mul_nonneg (by decide) hsum
                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                      | apply Int.add_nonneg
                      | decide
                  have n3940 : (w 0+w 7+w 9+w 13+w 17)<0 := by omega
                  have n7265 : (w 1+w 5+w 11+w 16+w 20)<0 := by omega
                  have n7625 : (w 1+w 6+w 11+w 15+w 20)<0 := by omega
                  have n7656 : (w 1+w 6+w 12+w 16+w 19)<0 := by omega
                  have n9830 : (w 2+w 4+w 10+w 15+w 20)<0 := by omega
                  have n10279 : (w 2+w 5+w 10+w 14+w 19)<0 := by omega
                  have n10319 : (w 2+w 5+w 11+w 15+w 18)<0 := by omega
                  have n12114 : (w 3+w 4+w 8+w 16+w 20)<0 := by omega
                  have n12268 : (w 3+w 4+w 12+w 14+w 19)<0 := by omega
                  have n13045 : (w 3+w 6+w 11+w 12+w 18)<0 := by omega
                  have n13089 : (w 3+w 6+w 12+w 15+w 16)<0 := by omega
                  have n14730 : (w 4+w 6+w 8+w 12+w 19)<0 := by omega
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
                have neg2793 : (w 0+w 4+w 8+w 15+w 19) < 0 := Int.lt_of_not_ge h2793
                have known0 : ∀ t ∈ ([[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  subst t
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg7265 := forced_negative_fast hs hno [[0,6,10,12,16]] [1,5,11,16,20] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7265
                have known1 : ∀ t ∈ ([[0,1,11,16,20],[0,2,8,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg7648 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19]] [1,6,12,14,20] known1 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7648
                have known2 : ∀ t ∈ ([[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg8322 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20]] [1,9,12,15,18] known2 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8322
                have known3 : ∀ t ∈ ([[0,1,11,16,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg10274 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,11,14,17]] [2,5,10,13,20] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10274
                have known4 : ∀ t ∈ ([[0,1,11,16,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  subst t
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg10678 := forced_negative_fast hs hno [[0,1,11,16,20]] [2,6,11,14,18] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10678
                have known5 : ∀ t ∈ ([[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg11370 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [2,9,12,13,17] known5 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11370
                have known6 : ∀ t ∈ ([[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg13079 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [3,6,12,13,17] known6 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13079
                have known7 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg13295 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,11,14,17]] [3,7,10,12,18] known7 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13295
                have neg13301 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,11,14,17]] [3,7,10,13,17] known7 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13301
                have neg13342 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [3,7,11,14,16] known5 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13342
                have neg13721 := forced_negative_fast hs hno [[0,1,11,16,20],[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [3,9,11,13,16] known5 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13721
                have known8 : ∀ t ∈ ([[0,1,11,16,20],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg15114 := forced_negative_fast hs hno [[0,1,11,16,20],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [4,7,10,12,17] known8 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15114
                let upper : Int :=
                  (210:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                  (126:Int)*(w 0-w 1) +
                  (168:Int)*(w 4-w 5) +
                  (126:Int)*(w 8-w 9) +
                  (147:Int)*(w 15-w 16) +
                  (126:Int)*(w 19-w 20)
                let lower : Int :=
                  (336:Int)*(w 0+w 4+w 8+w 15+w 19) +
                  (21:Int)*(w 1+w 5+w 11+w 16+w 20) +
                  (42:Int)*(w 1+w 6+w 12+w 14+w 20) +
                  (21:Int)*(w 1+w 9+w 12+w 15+w 18) +
                  (21:Int)*(w 2+w 5+w 10+w 13+w 20) +
                  (147:Int)*(w 2+w 6+w 11+w 14+w 18) +
                  (42:Int)*(w 2+w 9+w 12+w 13+w 17) +
                  (21:Int)*(w 3+w 6+w 12+w 13+w 17) +
                  (42:Int)*(w 3+w 7+w 10+w 12+w 18) +
                  (105:Int)*(w 3+w 7+w 10+w 13+w 17) +
                  (21:Int)*(w 3+w 7+w 11+w 14+w 16) +
                  (21:Int)*(w 3+w 9+w 11+w 13+w 16) +
                  (42:Int)*(w 4+w 7+w 10+w 12+w 17)
                have hpos : 0 ≤ upper := by
                  dsimp only [upper]
                  repeat' first
                    | exact Int.mul_nonneg (by decide) hsum
                    | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                    | apply Int.add_nonneg
                    | decide
                have n2793 : (w 0+w 4+w 8+w 15+w 19)<0 := by omega
                have n7265 : (w 1+w 5+w 11+w 16+w 20)<0 := by omega
                have n7648 : (w 1+w 6+w 12+w 14+w 20)<0 := by omega
                have n8322 : (w 1+w 9+w 12+w 15+w 18)<0 := by omega
                have n10274 : (w 2+w 5+w 10+w 13+w 20)<0 := by omega
                have n10678 : (w 2+w 6+w 11+w 14+w 18)<0 := by omega
                have n11370 : (w 2+w 9+w 12+w 13+w 17)<0 := by omega
                have n13079 : (w 3+w 6+w 12+w 13+w 17)<0 := by omega
                have n13295 : (w 3+w 7+w 10+w 12+w 18)<0 := by omega
                have n13301 : (w 3+w 7+w 10+w 13+w 17)<0 := by omega
                have n13342 : (w 3+w 7+w 11+w 14+w 16)<0 := by omega
                have n13721 : (w 3+w 9+w 11+w 13+w 16)<0 := by omega
                have n15114 : (w 4+w 7+w 10+w 12+w 17)<0 := by omega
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
              have neg878 : (w 0+w 1+w 11+w 16+w 20) < 0 := Int.lt_of_not_ge h878
              have known0 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg10347 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,6,10,12,16]] [2,5,12,15,18] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10347
              have known1 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg10598 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [2,6,9,14,19] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10598
              have neg10888 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [2,7,9,15,18] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10888
              have neg10958 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [2,7,11,13,18] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10958
              have known2 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg10968 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20]] [2,7,11,15,17] known2 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10968
              have known3 : ∀ t ∈ ([[0,4,6,11,20],[0,4,11,14,17],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg12564 := forced_negative_fast hs hno [[0,4,6,11,20],[0,4,11,14,17],[0,6,10,12,16]] [3,5,8,15,19] known3 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12564
              have known4 : ∀ t ∈ ([[0,4,6,11,20],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg12977 := forced_negative_fast hs hno [[0,4,6,11,20],[0,4,11,14,17]] [3,6,9,14,18] known4 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12977
              have known5 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg13301 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [3,7,10,13,17] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13301
              have neg14428 := forced_negative_fast hs hno [[0,4,6,11,20],[0,4,11,14,17],[0,6,10,12,16]] [4,5,9,13,19] known3 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14428
              have known6 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg14742 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17],[0,6,10,12,16]] [4,6,8,14,18] known6 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14742
              have neg14829 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [4,6,10,12,18] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14829
              have neg15076 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17]] [4,7,9,13,17] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15076
              have neg15334 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,11,14,17]] [4,8,10,12,17] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15334
              have known7 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg16774 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,4,11,14,17],[0,6,10,12,16]] [5,8,12,14,15] known7 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16774
              let upper : Int :=
                (315:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
                (42:Int)*(w 11-w 12)
              let lower : Int :=
                (315:Int)*(w 0+w 1+w 11+w 16+w 20) +
                (84:Int)*(w 2+w 5+w 12+w 15+w 18) +
                (147:Int)*(w 2+w 6+w 9+w 14+w 19) +
                (42:Int)*(w 2+w 7+w 9+w 15+w 18) +
                (21:Int)*(w 2+w 7+w 11+w 13+w 18) +
                (21:Int)*(w 2+w 7+w 11+w 15+w 17) +
                (105:Int)*(w 3+w 5+w 8+w 15+w 19) +
                (21:Int)*(w 3+w 6+w 9+w 14+w 18) +
                (189:Int)*(w 3+w 7+w 10+w 13+w 17) +
                (63:Int)*(w 4+w 5+w 9+w 13+w 19) +
                (84:Int)*(w 4+w 6+w 8+w 14+w 18) +
                (63:Int)*(w 4+w 6+w 10+w 12+w 18) +
                (42:Int)*(w 4+w 7+w 9+w 13+w 17) +
                (63:Int)*(w 4+w 8+w 10+w 12+w 17) +
                (63:Int)*(w 5+w 8+w 12+w 14+w 15)
              have hpos : 0 ≤ upper := by
                dsimp only [upper]
                repeat' first
                  | exact Int.mul_nonneg (by decide) hsum
                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                  | apply Int.add_nonneg
                  | decide
              have n878 : (w 0+w 1+w 11+w 16+w 20)<0 := by omega
              have n10347 : (w 2+w 5+w 12+w 15+w 18)<0 := by omega
              have n10598 : (w 2+w 6+w 9+w 14+w 19)<0 := by omega
              have n10888 : (w 2+w 7+w 9+w 15+w 18)<0 := by omega
              have n10958 : (w 2+w 7+w 11+w 13+w 18)<0 := by omega
              have n10968 : (w 2+w 7+w 11+w 15+w 17)<0 := by omega
              have n12564 : (w 3+w 5+w 8+w 15+w 19)<0 := by omega
              have n12977 : (w 3+w 6+w 9+w 14+w 18)<0 := by omega
              have n13301 : (w 3+w 7+w 10+w 13+w 17)<0 := by omega
              have n14428 : (w 4+w 5+w 9+w 13+w 19)<0 := by omega
              have n14742 : (w 4+w 6+w 8+w 14+w 18)<0 := by omega
              have n14829 : (w 4+w 6+w 10+w 12+w 18)<0 := by omega
              have n15076 : (w 4+w 7+w 9+w 13+w 17)<0 := by omega
              have n15334 : (w 4+w 8+w 10+w 12+w 17)<0 := by omega
              have n16774 : (w 5+w 8+w 12+w 14+w 15)<0 := by omega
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
            have neg2922 : (w 0+w 4+w 11+w 14+w 17) < 0 := Int.lt_of_not_ge h2922
            have known0 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              simp
            have neg7593 := forced_negative_fast hs hno [] [1,6,10,16,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7593
            have neg7875 := forced_negative_fast hs hno [] [1,7,10,15,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7875
            have neg8054 := forced_negative_fast hs hno [] [1,8,9,16,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8054
            have known1 : ∀ t ∈ ([[0,4,6,11,20],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg10243 := forced_negative_fast hs hno [[0,4,6,11,20],[0,6,10,12,16]] [2,5,9,16,19] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10243
            have neg10549 := forced_negative_fast hs hno [] [2,6,8,15,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10549
            have known2 : ∀ t ∈ ([[0,2,8,15,19],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg10593 := forced_negative_fast hs hno [[0,2,8,15,19],[0,6,10,12,16]] [2,6,9,13,20] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10593
            have neg10838 := forced_negative_fast hs hno [[0,4,6,11,20],[0,6,10,12,16]] [2,7,8,16,19] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10838
            have known3 : ∀ t ∈ ([[0,2,8,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              subst t
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg10923 := forced_negative_fast hs hno [[0,2,8,15,19]] [2,7,10,13,19] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10923
            have known4 : ∀ t ∈ ([[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              subst t
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg12918 := forced_negative_fast hs hno [[0,6,10,12,16]] [3,6,8,13,20] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12918
            have known5 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg13010 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18]] [3,6,10,12,19] known5 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13010
            have known6 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg13257 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,6,10,12,16]] [3,7,9,13,18] known6 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13257
            have neg13515 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18]] [3,8,10,12,18] known5 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13515
            have neg13562 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18]] [3,8,11,14,16] known5 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13562
            have known7 : ∀ t ∈ ([[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg16381 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,6,10,12,16]] [5,7,8,12,19] known7 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16381
            have neg16671 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,6,11,20],[0,4,9,13,18],[0,6,10,12,16]] [5,8,9,15,16] known7 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16671
            let upper : Int :=
              (210:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
              (105:Int)*(w 0-w 1) +
              (105:Int)*(w 4-w 5) +
              (126:Int)*(w 11-w 12) +
              (126:Int)*(w 14-w 15) +
              (105:Int)*(w 17-w 18)
            let lower : Int :=
              (315:Int)*(w 0+w 4+w 11+w 14+w 17) +
              (63:Int)*(w 1+w 6+w 10+w 16+w 20) +
              (21:Int)*(w 1+w 7+w 10+w 15+w 20) +
              (21:Int)*(w 1+w 8+w 9+w 16+w 20) +
              (63:Int)*(w 2+w 5+w 9+w 16+w 19) +
              (42:Int)*(w 2+w 6+w 8+w 15+w 20) +
              (21:Int)*(w 2+w 6+w 9+w 13+w 20) +
              (21:Int)*(w 2+w 7+w 8+w 16+w 19) +
              (63:Int)*(w 2+w 7+w 10+w 13+w 19) +
              (42:Int)*(w 3+w 6+w 8+w 13+w 20) +
              (42:Int)*(w 3+w 6+w 10+w 12+w 19) +
              (84:Int)*(w 3+w 7+w 9+w 13+w 18) +
              (21:Int)*(w 3+w 8+w 10+w 12+w 18) +
              (21:Int)*(w 3+w 8+w 11+w 14+w 16) +
              (21:Int)*(w 5+w 7+w 8+w 12+w 19) +
              (21:Int)*(w 5+w 8+w 9+w 15+w 16)
            have hpos : 0 ≤ upper := by
              dsimp only [upper]
              repeat' first
                | exact Int.mul_nonneg (by decide) hsum
                | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                | apply Int.add_nonneg
                | decide
            have n2922 : (w 0+w 4+w 11+w 14+w 17)<0 := by omega
            have n7593 : (w 1+w 6+w 10+w 16+w 20)<0 := by omega
            have n7875 : (w 1+w 7+w 10+w 15+w 20)<0 := by omega
            have n8054 : (w 1+w 8+w 9+w 16+w 20)<0 := by omega
            have n10243 : (w 2+w 5+w 9+w 16+w 19)<0 := by omega
            have n10549 : (w 2+w 6+w 8+w 15+w 20)<0 := by omega
            have n10593 : (w 2+w 6+w 9+w 13+w 20)<0 := by omega
            have n10838 : (w 2+w 7+w 8+w 16+w 19)<0 := by omega
            have n10923 : (w 2+w 7+w 10+w 13+w 19)<0 := by omega
            have n12918 : (w 3+w 6+w 8+w 13+w 20)<0 := by omega
            have n13010 : (w 3+w 6+w 10+w 12+w 19)<0 := by omega
            have n13257 : (w 3+w 7+w 9+w 13+w 18)<0 := by omega
            have n13515 : (w 3+w 8+w 10+w 12+w 18)<0 := by omega
            have n13562 : (w 3+w 8+w 11+w 14+w 16)<0 := by omega
            have n16381 : (w 5+w 7+w 8+w 12+w 19)<0 := by omega
            have n16671 : (w 5+w 8+w 9+w 15+w 16)<0 := by omega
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
          have neg2624 : (w 0+w 4+w 6+w 11+w 20) < 0 := Int.lt_of_not_ge h2624
          have known0 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
            simp
          have neg7938 := forced_negative_fast hs hno [] [1,7,12,15,19] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7938
          have known1 : ∀ t ∈ ([[0,2,8,15,19]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg8182 := forced_negative_fast hs hno [[0,2,8,15,19]] [1,8,13,16,18] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8182
          have neg8326 := forced_negative_fast hs hno [[0,2,8,15,19]] [1,9,12,16,18] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8326
          have known2 : ∀ t ∈ ([[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg10284 := forced_negative_fast hs hno [[0,6,10,12,16]] [2,5,10,15,19] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10284
          have known3 : ∀ t ∈ ([[0,2,8,15,19],[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg10368 := forced_negative_fast hs hno [[0,2,8,15,19],[0,6,10,12,16]] [2,5,13,15,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10368
          have neg10892 := forced_negative_fast hs hno [[0,2,8,15,19],[0,6,10,12,16]] [2,7,9,16,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10892
          have known4 : ∀ t ∈ ([[0,2,8,15,19],[0,4,9,13,18]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg11211 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,9,13,18]] [2,8,12,14,17] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11211
          have neg12614 := forced_negative_fast hs hno [[0,2,8,15,19],[0,6,10,12,16]] [3,5,9,14,19] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12614
          have neg13307 := forced_negative_fast hs hno [[0,2,8,15,19]] [3,7,10,14,17] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13307
          have neg13590 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,9,13,18]] [3,8,12,14,16] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13590
          have neg13686 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,9,13,18]] [3,9,10,13,17] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13686
          have neg16661 := forced_negative_fast hs hno [[0,2,8,15,19],[0,4,9,13,18]] [5,8,9,13,17] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16661
          let upper : Int :=
            (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0)))))))))))))))))))))
          let lower : Int :=
            (105:Int)*(w 0+w 4+w 6+w 11+w 20) +
            (42:Int)*(w 1+w 7+w 12+w 15+w 19) +
            (42:Int)*(w 1+w 8+w 13+w 16+w 18) +
            (21:Int)*(w 1+w 9+w 12+w 16+w 18) +
            (42:Int)*(w 2+w 5+w 10+w 15+w 19) +
            (21:Int)*(w 2+w 5+w 13+w 15+w 18) +
            (21:Int)*(w 2+w 7+w 9+w 16+w 18) +
            (21:Int)*(w 2+w 8+w 12+w 14+w 17) +
            (21:Int)*(w 3+w 5+w 9+w 14+w 19) +
            (42:Int)*(w 3+w 7+w 10+w 14+w 17) +
            (21:Int)*(w 3+w 8+w 12+w 14+w 16) +
            (21:Int)*(w 3+w 9+w 10+w 13+w 17) +
            (21:Int)*(w 5+w 8+w 9+w 13+w 17)
          have hpos : 0 ≤ upper := by
            dsimp only [upper]
            repeat' first
              | exact Int.mul_nonneg (by decide) hsum
              | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
              | apply Int.add_nonneg
              | decide
          have n2624 : (w 0+w 4+w 6+w 11+w 20)<0 := by omega
          have n7938 : (w 1+w 7+w 12+w 15+w 19)<0 := by omega
          have n8182 : (w 1+w 8+w 13+w 16+w 18)<0 := by omega
          have n8326 : (w 1+w 9+w 12+w 16+w 18)<0 := by omega
          have n10284 : (w 2+w 5+w 10+w 15+w 19)<0 := by omega
          have n10368 : (w 2+w 5+w 13+w 15+w 18)<0 := by omega
          have n10892 : (w 2+w 7+w 9+w 16+w 18)<0 := by omega
          have n11211 : (w 2+w 8+w 12+w 14+w 17)<0 := by omega
          have n12614 : (w 3+w 5+w 9+w 14+w 19)<0 := by omega
          have n13307 : (w 3+w 7+w 10+w 14+w 17)<0 := by omega
          have n13590 : (w 3+w 8+w 12+w 14+w 16)<0 := by omega
          have n13686 : (w 3+w 9+w 10+w 13+w 17)<0 := by omega
          have n16661 : (w 5+w 8+w 9+w 13+w 17)<0 := by omega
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
        have neg1553 : (w 0+w 2+w 8+w 15+w 19) < 0 := Int.lt_of_not_ge h1553
        have known0 : ∀ t ∈ ([[0,6,10,12,16]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg7265 := forced_negative_fast hs hno [[0,6,10,12,16]] [1,5,11,16,20] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7265
        have known1 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
          simp
        have neg7906 := forced_negative_fast hs hno [] [1,7,11,14,20] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7906
        have neg13022 := forced_negative_fast hs hno [] [3,6,10,14,18] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13022
        have neg13080 := forced_negative_fast hs hno [] [3,6,12,13,18] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13080
        have neg13343 := forced_negative_fast hs hno [] [3,7,11,14,17] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13343
        have neg14797 := forced_negative_fast hs hno [] [4,6,9,14,18] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14797
        have known2 : ∀ t ∈ ([[0,4,9,13,18]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg15151 := forced_negative_fast hs hno [[0,4,9,13,18]] [4,7,11,12,18] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15151
        have neg15773 := forced_negative_fast hs hno [[0,4,9,13,18]] [4,11,12,13,16] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15773
        have neg16206 := forced_negative_fast hs hno [[0,4,9,13,18]] [5,6,10,14,17] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16206
        have neg16486 := forced_negative_fast hs hno [[0,4,9,13,18]] [5,7,10,13,17] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16486
        have neg16900 := forced_negative_fast hs hno [[0,4,9,13,18]] [5,9,11,12,17] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16900
        let upper : Int :=
          (315:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
          (210:Int)*(w 0-w 1) +
          (210:Int)*(w 2-w 3) +
          (147:Int)*(w 3-w 4) +
          (210:Int)*(w 8-w 9) +
          (21:Int)*(w 11-w 12) +
          (210:Int)*(w 15-w 16) +
          (210:Int)*(w 19-w 20)
        let lower : Int :=
          (525:Int)*(w 0+w 2+w 8+w 15+w 19) +
          (42:Int)*(w 1+w 5+w 11+w 16+w 20) +
          (63:Int)*(w 1+w 7+w 11+w 14+w 20) +
          (105:Int)*(w 3+w 6+w 10+w 14+w 18) +
          (105:Int)*(w 3+w 6+w 12+w 13+w 18) +
          (42:Int)*(w 3+w 7+w 11+w 14+w 17) +
          (42:Int)*(w 4+w 6+w 9+w 14+w 18) +
          (63:Int)*(w 4+w 7+w 11+w 12+w 18) +
          (63:Int)*(w 4+w 11+w 12+w 13+w 16) +
          (63:Int)*(w 5+w 6+w 10+w 14+w 17) +
          (147:Int)*(w 5+w 7+w 10+w 13+w 17) +
          (63:Int)*(w 5+w 9+w 11+w 12+w 17)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n1553 : (w 0+w 2+w 8+w 15+w 19)<0 := by omega
        have n7265 : (w 1+w 5+w 11+w 16+w 20)<0 := by omega
        have n7906 : (w 1+w 7+w 11+w 14+w 20)<0 := by omega
        have n13022 : (w 3+w 6+w 10+w 14+w 18)<0 := by omega
        have n13080 : (w 3+w 6+w 12+w 13+w 18)<0 := by omega
        have n13343 : (w 3+w 7+w 11+w 14+w 17)<0 := by omega
        have n14797 : (w 4+w 6+w 9+w 14+w 18)<0 := by omega
        have n15151 : (w 4+w 7+w 11+w 12+w 18)<0 := by omega
        have n15773 : (w 4+w 11+w 12+w 13+w 16)<0 := by omega
        have n16206 : (w 5+w 6+w 10+w 14+w 17)<0 := by omega
        have n16486 : (w 5+w 7+w 10+w 13+w 17)<0 := by omega
        have n16900 : (w 5+w 9+w 11+w 12+w 17)<0 := by omega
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
      have neg3691 : (w 0+w 6+w 10+w 12+w 16) < 0 := Int.lt_of_not_ge h3691
      have known0 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
        simp
      have neg9902 := forced_negative_fast hs hno [] [2,4,12,18,19] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9902
      have neg9943 := forced_negative_fast hs hno [] [2,4,15,16,19] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9943
      have neg10240 := forced_negative_fast hs hno [] [2,5,9,15,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10240
      have neg12169 := forced_negative_fast hs hno [] [3,4,9,16,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12169
      have neg12565 := forced_negative_fast hs hno [] [3,5,8,15,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12565
      have neg12619 := forced_negative_fast hs hno [] [3,5,9,15,19] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12619
      have known1 : ∀ t ∈ ([[0,4,9,13,18]] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg13209 := forced_negative_fast hs hno [[0,4,9,13,18]] [3,7,8,14,19] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13209
      have neg13263 := forced_negative_fast hs hno [] [3,7,9,14,18] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13263
      have neg14380 := forced_negative_fast hs hno [] [4,5,8,14,20] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14380
      let upper : Int :=
        (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
        (105:Int)*(w 0-w 1) +
        (105:Int)*(w 6-w 7) +
        (42:Int)*(w 7-w 8) +
        (105:Int)*(w 10-w 11) +
        (147:Int)*(w 12-w 13) +
        (42:Int)*(w 13-w 14) +
        (147:Int)*(w 16-w 17) +
        (42:Int)*(w 17-w 18)
      let lower : Int :=
        (210:Int)*(w 0+w 6+w 10+w 12+w 16) +
        (42:Int)*(w 2+w 4+w 12+w 18+w 19) +
        (21:Int)*(w 2+w 4+w 15+w 16+w 19) +
        (42:Int)*(w 2+w 5+w 9+w 15+w 20) +
        (21:Int)*(w 3+w 4+w 9+w 16+w 20) +
        (21:Int)*(w 3+w 5+w 8+w 15+w 20) +
        (21:Int)*(w 3+w 5+w 9+w 15+w 19) +
        (21:Int)*(w 3+w 7+w 8+w 14+w 19) +
        (21:Int)*(w 3+w 7+w 9+w 14+w 18) +
        (21:Int)*(w 4+w 5+w 8+w 14+w 20)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n3691 : (w 0+w 6+w 10+w 12+w 16)<0 := by omega
      have n9902 : (w 2+w 4+w 12+w 18+w 19)<0 := by omega
      have n9943 : (w 2+w 4+w 15+w 16+w 19)<0 := by omega
      have n10240 : (w 2+w 5+w 9+w 15+w 20)<0 := by omega
      have n12169 : (w 3+w 4+w 9+w 16+w 20)<0 := by omega
      have n12565 : (w 3+w 5+w 8+w 15+w 20)<0 := by omega
      have n12619 : (w 3+w 5+w 9+w 15+w 19)<0 := by omega
      have n13209 : (w 3+w 7+w 8+w 14+w 19)<0 := by omega
      have n13263 : (w 3+w 7+w 9+w 14+w 18)<0 := by omega
      have n14380 : (w 4+w 5+w 8+w 14+w 20)<0 := by omega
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
    have neg2836 : (w 0+w 4+w 9+w 13+w 18) < 0 := Int.lt_of_not_ge h2836
    have known0 : ∀ t ∈ ([] : List (List (Fin 21))), 0 ≤ subsetSum w t := by
      simp
    have neg7914 := forced_negative_fast hs hno [] [1,7,11,16,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg7914
    have neg10549 := forced_negative_fast hs hno [] [2,6,8,15,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10549
    have neg11173 := forced_negative_fast hs hno [] [2,8,11,12,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg11173
    have neg13066 := forced_negative_fast hs hno [] [3,6,11,16,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13066
    have neg13316 := forced_negative_fast hs hno [] [3,7,10,16,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13316
    have neg13343 := forced_negative_fast hs hno [] [3,7,11,14,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13343
    have neg16560 := forced_negative_fast hs hno [] [5,7,12,15,16] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16560
    let upper : Int :=
      (105:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + 0))))))))))))))))))))) +
      (84:Int)*(w 0-w 1) +
      (84:Int)*(w 4-w 5) +
      (84:Int)*(w 9-w 10) +
      (42:Int)*(w 11-w 12) +
      (84:Int)*(w 13-w 14) +
      (21:Int)*(w 14-w 15) +
      (84:Int)*(w 18-w 19)
    let lower : Int :=
      (189:Int)*(w 0+w 4+w 9+w 13+w 18) +
      (21:Int)*(w 1+w 7+w 11+w 16+w 19) +
      (63:Int)*(w 2+w 6+w 8+w 15+w 20) +
      (42:Int)*(w 2+w 8+w 11+w 12+w 20) +
      (42:Int)*(w 3+w 6+w 11+w 16+w 17) +
      (21:Int)*(w 3+w 7+w 10+w 16+w 17) +
      (42:Int)*(w 3+w 7+w 11+w 14+w 17) +
      (21:Int)*(w 5+w 7+w 12+w 15+w 16)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n2836 : (w 0+w 4+w 9+w 13+w 18)<0 := by omega
    have n7914 : (w 1+w 7+w 11+w 16+w 19)<0 := by omega
    have n10549 : (w 2+w 6+w 8+w 15+w 20)<0 := by omega
    have n11173 : (w 2+w 8+w 11+w 12+w 20)<0 := by omega
    have n13066 : (w 3+w 6+w 11+w 16+w 17)<0 := by omega
    have n13316 : (w 3+w 7+w 10+w 16+w 17)<0 := by omega
    have n13343 : (w 3+w 7+w 11+w 14+w 17)<0 := by omega
    have n16560 : (w 5+w 7+w 12+w 15+w 16)<0 := by omega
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
