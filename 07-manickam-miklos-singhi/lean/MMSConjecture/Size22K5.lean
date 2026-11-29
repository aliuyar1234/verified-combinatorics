import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_22_5 : MMSHolds 22 5 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) at hsum
  by_cases h4375 : 0 ≤ (w 0+w 6+w 9+w 14+w 18)
  ·
    by_cases h2622 : 0 ≤ (w 0+w 3+w 8+w 15+w 20)
    ·
      by_cases h4831 : 0 ≤ (w 0+w 7+w 11+w 13+w 17)
      ·
        by_cases h1045 : 0 ≤ (w 0+w 1+w 12+w 16+w 21)
        ·
          by_cases h3356 : 0 ≤ (w 0+w 4+w 9+w 13+w 21)
          ·
            by_cases h3472 : 0 ≤ (w 0+w 4+w 11+w 16+w 19)
            ·
              by_cases h2045 : 0 ≤ (w 0+w 2+w 13+w 17+w 20)
              ·
                by_cases h4518 : 0 ≤ (w 0+w 6+w 12+w 15+w 19)
                ·
                  by_cases h3514 : 0 ≤ (w 0+w 4+w 12+w 17+w 21)
                  ·
                    by_cases h5170 : 0 ≤ (w 0+w 8+w 12+w 15+w 21)
                    ·
                      by_cases h5451 : 0 ≤ (w 0+w 9+w 14+w 18+w 21)
                      ·
                        have known0 : ∀ t ∈ ([] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                          simp
                        have neg5984 := forced_negative_fast hs hno [] [0,18,19,20,21] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg5984
                        have known1 : ∀ t ∈ ([[0,9,14,18,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          subst t
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg8770 := forced_negative_fast hs hno [[0,9,14,18,21]] [1,5,9,15,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8770
                        have neg8819 := forced_negative_fast hs hno [[0,9,14,18,21]] [1,5,10,14,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8819
                        have neg9212 := forced_negative_fast hs hno [[0,9,14,18,21]] [1,6,9,13,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9212
                        have neg9675 := forced_negative_fast hs hno [[0,9,14,18,21]] [1,7,11,13,16] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9675
                        have neg12119 := forced_negative_fast hs hno [[0,9,14,18,21]] [2,4,10,12,16] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12119
                        have neg13020 := forced_negative_fast hs hno [[0,9,14,18,21]] [2,6,8,13,15] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13020
                        have neg13541 := forced_negative_fast hs hno [[0,9,14,18,21]] [2,7,11,12,14] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13541
                        have neg14981 := forced_negative_fast hs hno [[0,9,14,18,21]] [3,4,7,12,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14981
                        have neg15050 := forced_negative_fast hs hno [[0,9,14,18,21]] [3,4,8,11,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15050
                        have neg15690 := forced_negative_fast hs hno [[0,9,14,18,21]] [3,5,9,13,14] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15690
                        have neg16054 := forced_negative_fast hs hno [[0,9,14,18,21]] [3,6,8,10,16] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16054
                        have neg18433 := forced_negative_fast hs hno [[0,9,14,18,21]] [4,6,8,10,15] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18433
                        let upper : Int :=
                          (220:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
                          (22:Int)*(w 3-w 4) +
                          (22:Int)*(w 10-w 11)
                        let lower : Int :=
                          (220:Int)*(w 0+w 18+w 19+w 20+w 21) +
                          (110:Int)*(w 1+w 5+w 9+w 15+w 17) +
                          (22:Int)*(w 1+w 5+w 10+w 14+w 17) +
                          (22:Int)*(w 1+w 6+w 9+w 13+w 17) +
                          (66:Int)*(w 1+w 7+w 11+w 13+w 16) +
                          (66:Int)*(w 2+w 4+w 10+w 12+w 16) +
                          (44:Int)*(w 2+w 6+w 8+w 13+w 15) +
                          (110:Int)*(w 2+w 7+w 11+w 12+w 14) +
                          (44:Int)*(w 3+w 4+w 7+w 12+w 17) +
                          (22:Int)*(w 3+w 4+w 8+w 11+w 17) +
                          (88:Int)*(w 3+w 5+w 9+w 13+w 14) +
                          (88:Int)*(w 3+w 6+w 8+w 10+w 16) +
                          (66:Int)*(w 4+w 6+w 8+w 10+w 15)
                        have hpos : 0 ≤ upper := by
                          dsimp only [upper]
                          repeat' first
                            | exact Int.mul_nonneg (by decide) hsum
                            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                            | apply Int.add_nonneg
                            | decide
                        have n5984 : (w 0+w 18+w 19+w 20+w 21)<0 := by omega
                        have n8770 : (w 1+w 5+w 9+w 15+w 17)<0 := by omega
                        have n8819 : (w 1+w 5+w 10+w 14+w 17)<0 := by omega
                        have n9212 : (w 1+w 6+w 9+w 13+w 17)<0 := by omega
                        have n9675 : (w 1+w 7+w 11+w 13+w 16)<0 := by omega
                        have n12119 : (w 2+w 4+w 10+w 12+w 16)<0 := by omega
                        have n13020 : (w 2+w 6+w 8+w 13+w 15)<0 := by omega
                        have n13541 : (w 2+w 7+w 11+w 12+w 14)<0 := by omega
                        have n14981 : (w 3+w 4+w 7+w 12+w 17)<0 := by omega
                        have n15050 : (w 3+w 4+w 8+w 11+w 17)<0 := by omega
                        have n15690 : (w 3+w 5+w 9+w 13+w 14)<0 := by omega
                        have n16054 : (w 3+w 6+w 8+w 10+w 16)<0 := by omega
                        have n18433 : (w 4+w 6+w 8+w 10+w 15)<0 := by omega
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
                        have neg5451 : (w 0+w 9+w 14+w 18+w 21) < 0 := Int.lt_of_not_ge h5451
                        have known0 : ∀ t ∈ ([[0,4,12,17,21],[0,8,12,15,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg8878 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [1,5,11,16,20] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8878
                        have neg8909 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [1,5,12,15,20] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8909
                        have neg9332 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [1,6,11,16,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9332
                        have neg9651 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [1,7,10,16,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9651
                        have neg9691 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [1,7,11,15,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9691
                        have neg12023 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [2,4,8,15,20] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12023
                        have neg13188 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [2,6,11,13,17] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13188
                        have neg15070 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [3,4,8,13,20] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15070
                        have known1 : ∀ t ∈ ([[0,2,13,17,20],[0,4,12,17,21],[0,8,12,15,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                          rcases ht with rfl|rfl|rfl
                          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                        have neg15282 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,8,12,15,21]] [3,4,12,15,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15282
                        have neg15621 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [3,5,8,12,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15621
                        have neg15760 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,8,12,15,21]] [3,5,10,15,16] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15760
                        have neg16067 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,8,12,15,21]] [3,6,8,11,19] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16067
                        have neg16082 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,8,12,15,21]] [3,6,8,13,17] known1 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16082
                        have neg16558 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [3,7,10,12,16] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16558
                        have neg17931 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [4,5,7,13,19] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg17931
                        have neg18120 := forced_negative_fast hs hno [[0,4,12,17,21],[0,8,12,15,21]] [4,5,10,12,17] known0 (by simp) (by decide)
                        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18120
                        let upper : Int :=
                          (330:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0))))))))))))))))))))))
                        let lower : Int :=
                          (330:Int)*(w 0+w 9+w 14+w 18+w 21) +
                          (44:Int)*(w 1+w 5+w 11+w 16+w 20) +
                          (110:Int)*(w 1+w 5+w 12+w 15+w 20) +
                          (22:Int)*(w 1+w 6+w 11+w 16+w 19) +
                          (132:Int)*(w 1+w 7+w 10+w 16+w 19) +
                          (22:Int)*(w 1+w 7+w 11+w 15+w 19) +
                          (154:Int)*(w 2+w 4+w 8+w 15+w 20) +
                          (176:Int)*(w 2+w 6+w 11+w 13+w 17) +
                          (22:Int)*(w 3+w 4+w 8+w 13+w 20) +
                          (22:Int)*(w 3+w 4+w 12+w 15+w 17) +
                          (22:Int)*(w 3+w 5+w 8+w 12+w 19) +
                          (22:Int)*(w 3+w 5+w 10+w 15+w 16) +
                          (66:Int)*(w 3+w 6+w 8+w 11+w 19) +
                          (66:Int)*(w 3+w 6+w 8+w 13+w 17) +
                          (110:Int)*(w 3+w 7+w 10+w 12+w 16) +
                          (66:Int)*(w 4+w 5+w 7+w 13+w 19) +
                          (66:Int)*(w 4+w 5+w 10+w 12+w 17)
                        have hpos : 0 ≤ upper := by
                          dsimp only [upper]
                          repeat' first
                            | exact Int.mul_nonneg (by decide) hsum
                            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                            | apply Int.add_nonneg
                            | decide
                        have n5451 : (w 0+w 9+w 14+w 18+w 21)<0 := by omega
                        have n8878 : (w 1+w 5+w 11+w 16+w 20)<0 := by omega
                        have n8909 : (w 1+w 5+w 12+w 15+w 20)<0 := by omega
                        have n9332 : (w 1+w 6+w 11+w 16+w 19)<0 := by omega
                        have n9651 : (w 1+w 7+w 10+w 16+w 19)<0 := by omega
                        have n9691 : (w 1+w 7+w 11+w 15+w 19)<0 := by omega
                        have n12023 : (w 2+w 4+w 8+w 15+w 20)<0 := by omega
                        have n13188 : (w 2+w 6+w 11+w 13+w 17)<0 := by omega
                        have n15070 : (w 3+w 4+w 8+w 13+w 20)<0 := by omega
                        have n15282 : (w 3+w 4+w 12+w 15+w 17)<0 := by omega
                        have n15621 : (w 3+w 5+w 8+w 12+w 19)<0 := by omega
                        have n15760 : (w 3+w 5+w 10+w 15+w 16)<0 := by omega
                        have n16067 : (w 3+w 6+w 8+w 11+w 19)<0 := by omega
                        have n16082 : (w 3+w 6+w 8+w 13+w 17)<0 := by omega
                        have n16558 : (w 3+w 7+w 10+w 12+w 16)<0 := by omega
                        have n17931 : (w 4+w 5+w 7+w 13+w 19)<0 := by omega
                        have n18120 : (w 4+w 5+w 10+w 12+w 17)<0 := by omega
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
                      have neg5170 : (w 0+w 8+w 12+w 15+w 21) < 0 := Int.lt_of_not_ge h5170
                      have known0 : ∀ t ∈ ([[0,2,13,17,20],[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg9333 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [1,6,11,16,20] known0 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9333
                      have known1 : ∀ t ∈ ([[0,4,12,17,21],[0,6,12,15,19]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg9652 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19]] [1,7,10,16,20] known1 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9652
                      have known2 : ∀ t ∈ ([[0,2,13,17,20],[0,4,12,17,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg9732 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21]] [1,7,12,16,19] known2 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9732
                      have known3 : ∀ t ∈ ([[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                        rcases ht with rfl|rfl|rfl
                        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                      have neg12197 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [2,4,11,17,19] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12197
                      have neg12697 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [2,5,10,14,19] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12697
                      have neg13151 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [2,6,10,14,18] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13151
                      have neg15701 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [3,5,9,14,18] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15701
                      have neg16203 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [3,6,10,13,17] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16203
                      have neg16512 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [3,7,9,13,17] known0 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16512
                      have neg18074 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [4,5,9,13,18] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18074
                      have neg18387 := forced_negative_fast hs hno [[0,4,12,17,21],[0,6,12,15,19],[0,7,11,13,17]] [4,6,7,13,20] known3 (by simp) (by decide)
                      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18387
                      let upper : Int :=
                        (110:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
                        (22:Int)*(w 12-w 13)
                      let lower : Int :=
                        (110:Int)*(w 0+w 8+w 12+w 15+w 21) +
                        (44:Int)*(w 1+w 6+w 11+w 16+w 20) +
                        (44:Int)*(w 1+w 7+w 10+w 16+w 20) +
                        (22:Int)*(w 1+w 7+w 12+w 16+w 19) +
                        (66:Int)*(w 2+w 4+w 11+w 17+w 19) +
                        (22:Int)*(w 2+w 5+w 10+w 14+w 19) +
                        (22:Int)*(w 2+w 6+w 10+w 14+w 18) +
                        (66:Int)*(w 3+w 5+w 9+w 14+w 18) +
                        (22:Int)*(w 3+w 6+w 10+w 13+w 17) +
                        (22:Int)*(w 3+w 7+w 9+w 13+w 17) +
                        (22:Int)*(w 4+w 5+w 9+w 13+w 18) +
                        (22:Int)*(w 4+w 6+w 7+w 13+w 20)
                      have hpos : 0 ≤ upper := by
                        dsimp only [upper]
                        repeat' first
                          | exact Int.mul_nonneg (by decide) hsum
                          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                          | apply Int.add_nonneg
                          | decide
                      have n5170 : (w 0+w 8+w 12+w 15+w 21)<0 := by omega
                      have n9333 : (w 1+w 6+w 11+w 16+w 20)<0 := by omega
                      have n9652 : (w 1+w 7+w 10+w 16+w 20)<0 := by omega
                      have n9732 : (w 1+w 7+w 12+w 16+w 19)<0 := by omega
                      have n12197 : (w 2+w 4+w 11+w 17+w 19)<0 := by omega
                      have n12697 : (w 2+w 5+w 10+w 14+w 19)<0 := by omega
                      have n13151 : (w 2+w 6+w 10+w 14+w 18)<0 := by omega
                      have n15701 : (w 3+w 5+w 9+w 14+w 18)<0 := by omega
                      have n16203 : (w 3+w 6+w 10+w 13+w 17)<0 := by omega
                      have n16512 : (w 3+w 7+w 9+w 13+w 17)<0 := by omega
                      have n18074 : (w 4+w 5+w 9+w 13+w 18)<0 := by omega
                      have n18387 : (w 4+w 6+w 7+w 13+w 20)<0 := by omega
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
                    have neg3514 : (w 0+w 4+w 12+w 17+w 21) < 0 := Int.lt_of_not_ge h3514
                    have known0 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg9697 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21]] [1,7,11,16,20] known0 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9697
                    have known1 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg9728 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19]] [1,7,12,15,20] known1 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9728
                    have known2 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21],[0,6,12,15,19]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg9978 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,6,12,15,19]] [1,8,11,15,20] known2 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9978
                    have known3 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg10018 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21]] [1,8,12,16,19] known3 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10018
                    have known4 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg12703 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] [2,5,10,15,19] known4 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12703
                    have neg13091 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] [2,6,9,13,20] known4 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13091
                    have known5 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg13461 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19]] [2,7,9,14,19] known5 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13461
                    have neg13839 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19]] [2,8,11,13,18] known5 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13839
                    have known6 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21],[0,6,12,15,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg16091 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,6,12,15,19],[0,7,11,13,17]] [3,6,8,14,19] known6 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16091
                    have neg16156 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,6,12,15,19],[0,7,11,13,17]] [3,6,9,14,18] known6 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16156
                    have known7 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                      all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                    have neg16448 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] [3,7,8,13,19] known7 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16448
                    have neg20766 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,12,15,19],[0,7,11,13,17]] [5,7,10,13,16] known7 (by simp) (by decide)
                    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20766
                    let upper : Int :=
                      (220:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
                      (44:Int)*(w 7-w 8) +
                      (44:Int)*(w 12-w 13)
                    let lower : Int :=
                      (220:Int)*(w 0+w 4+w 12+w 17+w 21) +
                      (110:Int)*(w 1+w 7+w 11+w 16+w 20) +
                      (22:Int)*(w 1+w 7+w 12+w 15+w 20) +
                      (66:Int)*(w 1+w 8+w 11+w 15+w 20) +
                      (22:Int)*(w 1+w 8+w 12+w 16+w 19) +
                      (132:Int)*(w 2+w 5+w 10+w 15+w 19) +
                      (22:Int)*(w 2+w 6+w 9+w 13+w 20) +
                      (22:Int)*(w 2+w 7+w 9+w 14+w 19) +
                      (44:Int)*(w 2+w 8+w 11+w 13+w 18) +
                      (22:Int)*(w 3+w 6+w 8+w 14+w 19) +
                      (176:Int)*(w 3+w 6+w 9+w 14+w 18) +
                      (22:Int)*(w 3+w 7+w 8+w 13+w 19) +
                      (88:Int)*(w 5+w 7+w 10+w 13+w 16)
                    have hpos : 0 ≤ upper := by
                      dsimp only [upper]
                      repeat' first
                        | exact Int.mul_nonneg (by decide) hsum
                        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                        | apply Int.add_nonneg
                        | decide
                    have n3514 : (w 0+w 4+w 12+w 17+w 21)<0 := by omega
                    have n9697 : (w 1+w 7+w 11+w 16+w 20)<0 := by omega
                    have n9728 : (w 1+w 7+w 12+w 15+w 20)<0 := by omega
                    have n9978 : (w 1+w 8+w 11+w 15+w 20)<0 := by omega
                    have n10018 : (w 1+w 8+w 12+w 16+w 19)<0 := by omega
                    have n12703 : (w 2+w 5+w 10+w 15+w 19)<0 := by omega
                    have n13091 : (w 2+w 6+w 9+w 13+w 20)<0 := by omega
                    have n13461 : (w 2+w 7+w 9+w 14+w 19)<0 := by omega
                    have n13839 : (w 2+w 8+w 11+w 13+w 18)<0 := by omega
                    have n16091 : (w 3+w 6+w 8+w 14+w 19)<0 := by omega
                    have n16156 : (w 3+w 6+w 9+w 14+w 18)<0 := by omega
                    have n16448 : (w 3+w 7+w 8+w 13+w 19)<0 := by omega
                    have n20766 : (w 5+w 7+w 10+w 13+w 16)<0 := by omega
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
                  have neg4518 : (w 0+w 6+w 12+w 15+w 19) < 0 := Int.lt_of_not_ge h4518
                  have known0 : ∀ t ∈ ([[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    subst t
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg8943 := forced_negative_fast hs hno [[0,7,11,13,17]] [1,5,13,16,21] known0 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8943
                  have known1 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg9697 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21]] [1,7,11,16,20] known1 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9697
                  have known2 : ∀ t ∈ ([[0,2,13,17,20],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg12099 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [2,4,9,17,21] known2 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12099
                  have known3 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg12698 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [2,5,10,14,20] known3 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12698
                  have known4 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg13801 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [2,8,10,14,18] known4 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13801
                  have known5 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg15631 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [3,5,8,13,21] known5 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15631
                  have known6 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg16574 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18]] [3,7,10,14,17] known6 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16574
                  have known7 : ∀ t ∈ ([[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg16799 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [3,8,9,13,18] known7 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16799
                  have known8 : ∀ t ∈ ([[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                    rcases ht with rfl|rfl|rfl
                    all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                  have neg16898 := forced_negative_fast hs hno [[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19]] [3,8,11,13,17] known8 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16898
                  have neg18136 := forced_negative_fast hs hno [[0,1,12,16,21],[0,2,13,17,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [4,5,10,14,18] known3 (by simp) (by decide)
                  simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18136
                  let upper : Int :=
                    (110:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0))))))))))))))))))))))
                  let lower : Int :=
                    (110:Int)*(w 0+w 6+w 12+w 15+w 19) +
                    (22:Int)*(w 1+w 5+w 13+w 16+w 21) +
                    (88:Int)*(w 1+w 7+w 11+w 16+w 20) +
                    (66:Int)*(w 2+w 4+w 9+w 17+w 21) +
                    (22:Int)*(w 2+w 5+w 10+w 14+w 20) +
                    (22:Int)*(w 2+w 8+w 10+w 14+w 18) +
                    (22:Int)*(w 3+w 5+w 8+w 13+w 21) +
                    (22:Int)*(w 3+w 7+w 10+w 14+w 17) +
                    (44:Int)*(w 3+w 8+w 9+w 13+w 18) +
                    (22:Int)*(w 3+w 8+w 11+w 13+w 17) +
                    (44:Int)*(w 4+w 5+w 10+w 14+w 18)
                  have hpos : 0 ≤ upper := by
                    dsimp only [upper]
                    repeat' first
                      | exact Int.mul_nonneg (by decide) hsum
                      | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                      | apply Int.add_nonneg
                      | decide
                  have n4518 : (w 0+w 6+w 12+w 15+w 19)<0 := by omega
                  have n8943 : (w 1+w 5+w 13+w 16+w 21)<0 := by omega
                  have n9697 : (w 1+w 7+w 11+w 16+w 20)<0 := by omega
                  have n12099 : (w 2+w 4+w 9+w 17+w 21)<0 := by omega
                  have n12698 : (w 2+w 5+w 10+w 14+w 20)<0 := by omega
                  have n13801 : (w 2+w 8+w 10+w 14+w 18)<0 := by omega
                  have n15631 : (w 3+w 5+w 8+w 13+w 21)<0 := by omega
                  have n16574 : (w 3+w 7+w 10+w 14+w 17)<0 := by omega
                  have n16799 : (w 3+w 8+w 9+w 13+w 18)<0 := by omega
                  have n16898 : (w 3+w 8+w 11+w 13+w 17)<0 := by omega
                  have n18136 : (w 4+w 5+w 10+w 14+w 18)<0 := by omega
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
                have neg2045 : (w 0+w 2+w 13+w 17+w 20) < 0 := Int.lt_of_not_ge h2045
                have known0 : ∀ t ∈ ([[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  subst t
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg9334 := forced_negative_fast hs hno [[0,7,11,13,17]] [1,6,11,16,21] known0 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9334
                have known1 : ∀ t ∈ ([[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  subst t
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg9733 := forced_negative_fast hs hno [[0,4,9,13,21]] [1,7,12,16,20] known1 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9733
                have known2 : ∀ t ∈ ([[0,1,12,16,21],[0,4,11,16,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg9934 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,11,16,19],[0,7,11,13,17]] [1,8,10,15,21] known2 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9934
                have known3 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg15708 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [3,5,9,15,19] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15708
                have known4 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg15757 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [3,5,10,14,19] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15757
                have neg16162 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [3,6,9,15,18] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16162
                have neg16520 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [3,7,9,14,18] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16520
                have neg18471 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [4,6,8,14,19] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18471
                have neg18940 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [4,7,10,12,18] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18940
                have known5 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg19284 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18]] [4,8,11,14,16] known5 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19284
                have known6 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
                  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
                have neg20342 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [5,6,9,12,19] known6 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20342
                have neg20654 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [5,7,8,14,18] known6 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20654
                have neg21038 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,7,11,13,17]] [5,8,10,11,19] known4 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21038
                have neg22144 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,4,11,16,19],[0,6,9,14,18],[0,7,11,13,17]] [6,7,10,15,16] known3 (by simp) (by decide)
                simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22144
                let upper : Int :=
                  (1320:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
                  (286:Int)*(w 10-w 11) +
                  (286:Int)*(w 20-w 21)
                let lower : Int :=
                  (1320:Int)*(w 0+w 2+w 13+w 17+w 20) +
                  (506:Int)*(w 1+w 6+w 11+w 16+w 21) +
                  (286:Int)*(w 1+w 7+w 12+w 16+w 20) +
                  (528:Int)*(w 1+w 8+w 10+w 15+w 21) +
                  (462:Int)*(w 3+w 5+w 9+w 15+w 19) +
                  (352:Int)*(w 3+w 5+w 10+w 14+w 19) +
                  (308:Int)*(w 3+w 6+w 9+w 15+w 18) +
                  (198:Int)*(w 3+w 7+w 9+w 14+w 18) +
                  (132:Int)*(w 4+w 6+w 8+w 14+w 19) +
                  (682:Int)*(w 4+w 7+w 10+w 12+w 18) +
                  (506:Int)*(w 4+w 8+w 11+w 14+w 16) +
                  (352:Int)*(w 5+w 6+w 9+w 12+w 19) +
                  (132:Int)*(w 5+w 7+w 8+w 14+w 18) +
                  (22:Int)*(w 5+w 8+w 10+w 11+w 19) +
                  (22:Int)*(w 6+w 7+w 10+w 15+w 16)
                have hpos : 0 ≤ upper := by
                  dsimp only [upper]
                  repeat' first
                    | exact Int.mul_nonneg (by decide) hsum
                    | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                    | apply Int.add_nonneg
                    | decide
                have n2045 : (w 0+w 2+w 13+w 17+w 20)<0 := by omega
                have n9334 : (w 1+w 6+w 11+w 16+w 21)<0 := by omega
                have n9733 : (w 1+w 7+w 12+w 16+w 20)<0 := by omega
                have n9934 : (w 1+w 8+w 10+w 15+w 21)<0 := by omega
                have n15708 : (w 3+w 5+w 9+w 15+w 19)<0 := by omega
                have n15757 : (w 3+w 5+w 10+w 14+w 19)<0 := by omega
                have n16162 : (w 3+w 6+w 9+w 15+w 18)<0 := by omega
                have n16520 : (w 3+w 7+w 9+w 14+w 18)<0 := by omega
                have n18471 : (w 4+w 6+w 8+w 14+w 19)<0 := by omega
                have n18940 : (w 4+w 7+w 10+w 12+w 18)<0 := by omega
                have n19284 : (w 4+w 8+w 11+w 14+w 16)<0 := by omega
                have n20342 : (w 5+w 6+w 9+w 12+w 19)<0 := by omega
                have n20654 : (w 5+w 7+w 8+w 14+w 18)<0 := by omega
                have n21038 : (w 5+w 8+w 10+w 11+w 19)<0 := by omega
                have n22144 : (w 6+w 7+w 10+w 15+w 16)<0 := by omega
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
              have neg3472 : (w 0+w 4+w 11+w 16+w 19) < 0 := Int.lt_of_not_ge h3472
              have known0 : ∀ t ∈ ([[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                subst t
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg9293 := forced_negative_fast hs hno [[0,7,11,13,17]] [1,6,10,17,21] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9293
              have known1 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg10014 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21]] [1,8,12,15,20] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10014
              have known2 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg12704 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,7,11,13,17]] [2,5,10,15,20] known2 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12704
              have known3 : ∀ t ∈ ([[0,1,12,16,21],[0,4,9,13,21],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg13039 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21],[0,6,9,14,18],[0,7,11,13,17]] [2,6,8,15,21] known3 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13039
              have known4 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg13266 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,7,11,13,17]] [2,6,13,15,18] known4 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13266
              have neg13462 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,7,11,13,17]] [2,7,9,14,20] known4 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13462
              have neg13882 := forced_negative_fast hs hno [[0,1,12,16,21],[0,4,9,13,21]] [2,8,12,14,18] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13882
              have known5 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg15697 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] [3,5,9,13,21] known5 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15697
              have known6 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg15703 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,6,9,14,18],[0,7,11,13,17]] [3,5,9,14,20] known6 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15703
              have known7 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg16655 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21]] [3,7,12,14,17] known7 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16655
              have known8 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl|rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg16854 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,6,9,14,18]] [3,8,10,13,18] known8 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16854
              have neg20713 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,4,9,13,21],[0,7,11,13,17]] [5,7,9,13,18] known4 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20713
              let upper : Int :=
                (110:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0))))))))))))))))))))))
              let lower : Int :=
                (110:Int)*(w 0+w 4+w 11+w 16+w 19) +
                (66:Int)*(w 1+w 6+w 10+w 17+w 21) +
                (44:Int)*(w 1+w 8+w 12+w 15+w 20) +
                (22:Int)*(w 2+w 5+w 10+w 15+w 20) +
                (22:Int)*(w 2+w 6+w 8+w 15+w 21) +
                (22:Int)*(w 2+w 6+w 13+w 15+w 18) +
                (22:Int)*(w 2+w 7+w 9+w 14+w 20) +
                (22:Int)*(w 2+w 8+w 12+w 14+w 18) +
                (22:Int)*(w 3+w 5+w 9+w 13+w 21) +
                (22:Int)*(w 3+w 5+w 9+w 14+w 20) +
                (44:Int)*(w 3+w 7+w 12+w 14+w 17) +
                (22:Int)*(w 3+w 8+w 10+w 13+w 18) +
                (44:Int)*(w 5+w 7+w 9+w 13+w 18)
              have hpos : 0 ≤ upper := by
                dsimp only [upper]
                repeat' first
                  | exact Int.mul_nonneg (by decide) hsum
                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                  | apply Int.add_nonneg
                  | decide
              have n3472 : (w 0+w 4+w 11+w 16+w 19)<0 := by omega
              have n9293 : (w 1+w 6+w 10+w 17+w 21)<0 := by omega
              have n10014 : (w 1+w 8+w 12+w 15+w 20)<0 := by omega
              have n12704 : (w 2+w 5+w 10+w 15+w 20)<0 := by omega
              have n13039 : (w 2+w 6+w 8+w 15+w 21)<0 := by omega
              have n13266 : (w 2+w 6+w 13+w 15+w 18)<0 := by omega
              have n13462 : (w 2+w 7+w 9+w 14+w 20)<0 := by omega
              have n13882 : (w 2+w 8+w 12+w 14+w 18)<0 := by omega
              have n15697 : (w 3+w 5+w 9+w 13+w 21)<0 := by omega
              have n15703 : (w 3+w 5+w 9+w 14+w 20)<0 := by omega
              have n16655 : (w 3+w 7+w 12+w 14+w 17)<0 := by omega
              have n16854 : (w 3+w 8+w 10+w 13+w 18)<0 := by omega
              have n20713 : (w 5+w 7+w 9+w 13+w 18)<0 := by omega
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
            have neg3356 : (w 0+w 4+w 9+w 13+w 21) < 0 := Int.lt_of_not_ge h3356
            have known0 : ∀ t ∈ ([[0,1,12,16,21],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg9373 := forced_negative_fast hs hno [[0,1,12,16,21],[0,7,11,13,17]] [1,6,12,17,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9373
            have known1 : ∀ t ∈ ([[0,1,12,16,21]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              subst t
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg9733 := forced_negative_fast hs hno [[0,1,12,16,21]] [1,7,12,16,20] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9733
            have neg9983 := forced_negative_fast hs hno [[0,1,12,16,21]] [1,8,11,16,20] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg9983
            have neg10050 := forced_negative_fast hs hno [[0,1,12,16,21]] [1,8,13,17,19] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10050
            have neg12749 := forced_negative_fast hs hno [[0,1,12,16,21],[0,7,11,13,17]] [2,5,11,15,20] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12749
            have known2 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg12789 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,7,11,13,17]] [2,5,12,16,19] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12789
            have known3 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg13561 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20]] [2,7,11,14,19] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13561
            have neg13571 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20]] [2,7,11,16,18] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13571
            have neg15763 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,7,11,13,17]] [3,5,10,15,19] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15763
            have neg16217 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,7,11,13,17]] [3,6,10,15,18] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16217
            have neg16941 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20]] [3,8,12,14,17] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16941
            have neg20655 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,7,11,13,17]] [5,7,8,14,19] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20655
            have known4 : ∀ t ∈ ([[0,1,12,16,21],[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg21053 := forced_negative_fast hs hno [[0,1,12,16,21],[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] [5,8,10,13,17] known4 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21053
            let upper : Int :=
              (110:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
              (44:Int)*(w 13-w 14)
            let lower : Int :=
              (110:Int)*(w 0+w 4+w 9+w 13+w 21) +
              (44:Int)*(w 1+w 6+w 12+w 17+w 20) +
              (22:Int)*(w 1+w 7+w 12+w 16+w 20) +
              (22:Int)*(w 1+w 8+w 11+w 16+w 20) +
              (22:Int)*(w 1+w 8+w 13+w 17+w 19) +
              (22:Int)*(w 2+w 5+w 11+w 15+w 20) +
              (22:Int)*(w 2+w 5+w 12+w 16+w 19) +
              (22:Int)*(w 2+w 7+w 11+w 14+w 19) +
              (44:Int)*(w 2+w 7+w 11+w 16+w 18) +
              (22:Int)*(w 3+w 5+w 10+w 15+w 19) +
              (66:Int)*(w 3+w 6+w 10+w 15+w 18) +
              (22:Int)*(w 3+w 8+w 12+w 14+w 17) +
              (22:Int)*(w 5+w 7+w 8+w 14+w 19) +
              (22:Int)*(w 5+w 8+w 10+w 13+w 17)
            have hpos : 0 ≤ upper := by
              dsimp only [upper]
              repeat' first
                | exact Int.mul_nonneg (by decide) hsum
                | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                | apply Int.add_nonneg
                | decide
            have n3356 : (w 0+w 4+w 9+w 13+w 21)<0 := by omega
            have n9373 : (w 1+w 6+w 12+w 17+w 20)<0 := by omega
            have n9733 : (w 1+w 7+w 12+w 16+w 20)<0 := by omega
            have n9983 : (w 1+w 8+w 11+w 16+w 20)<0 := by omega
            have n10050 : (w 1+w 8+w 13+w 17+w 19)<0 := by omega
            have n12749 : (w 2+w 5+w 11+w 15+w 20)<0 := by omega
            have n12789 : (w 2+w 5+w 12+w 16+w 19)<0 := by omega
            have n13561 : (w 2+w 7+w 11+w 14+w 19)<0 := by omega
            have n13571 : (w 2+w 7+w 11+w 16+w 18)<0 := by omega
            have n15763 : (w 3+w 5+w 10+w 15+w 19)<0 := by omega
            have n16217 : (w 3+w 6+w 10+w 15+w 18)<0 := by omega
            have n16941 : (w 3+w 8+w 12+w 14+w 17)<0 := by omega
            have n20655 : (w 5+w 7+w 8+w 14+w 19)<0 := by omega
            have n21053 : (w 5+w 8+w 10+w 13+w 17)<0 := by omega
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
          have neg1045 : (w 0+w 1+w 12+w 16+w 21) < 0 := Int.lt_of_not_ge h1045
          have known0 : ∀ t ∈ ([[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg12709 := forced_negative_fast hs hno [[0,7,11,13,17]] [2,5,10,16,20] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12709
          have known1 : ∀ t ∈ ([[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg12749 := forced_negative_fast hs hno [[0,6,9,14,18],[0,7,11,13,17]] [2,5,11,15,20] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12749
          have known2 : ∀ t ∈ ([[0,3,8,15,20]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg13517 := forced_negative_fast hs hno [[0,3,8,15,20]] [2,7,10,14,20] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13517
          have known3 : ∀ t ∈ ([[0,3,8,15,20],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg13762 := forced_negative_fast hs hno [[0,3,8,15,20],[0,7,11,13,17]] [2,8,9,17,19] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13762
          have neg13888 := forced_negative_fast hs hno [[0,3,8,15,20]] [2,8,12,15,18] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13888
          have neg16158 := forced_negative_fast hs hno [[0,7,11,13,17]] [3,6,9,14,20] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16158
          have neg16212 := forced_negative_fast hs hno [[0,3,8,15,20],[0,7,11,13,17]] [3,6,10,14,19] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16212
          have neg16262 := forced_negative_fast hs hno [[0,3,8,15,20]] [3,6,11,15,18] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16262
          have neg16581 := forced_negative_fast hs hno [[0,3,8,15,20]] [3,7,10,15,18] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16581
          have neg16620 := forced_negative_fast hs hno [[0,3,8,15,20]] [3,7,11,14,18] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16620
          have neg18486 := forced_negative_fast hs hno [[0,3,8,15,20],[0,7,11,13,17]] [4,6,8,17,19] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18486
          have known4 : ∀ t ∈ ([[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg18894 := forced_negative_fast hs hno [[0,3,8,15,20],[0,6,9,14,18],[0,7,11,13,17]] [4,7,9,13,19] known4 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18894
          have known5 : ∀ t ∈ ([[0,3,8,15,20],[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg19246 := forced_negative_fast hs hno [[0,3,8,15,20],[0,6,9,14,18]] [4,8,10,15,17] known5 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19246
          have neg20411 := forced_negative_fast hs hno [[0,3,8,15,20],[0,7,11,13,17]] [5,6,10,14,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20411
          have neg21098 := forced_negative_fast hs hno [[0,3,8,15,20],[0,6,9,14,18]] [5,8,11,13,17] known5 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21098
          let upper : Int :=
            (220:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
            (22:Int)*(w 7-w 8) +
            (44:Int)*(w 12-w 13) +
            (66:Int)*(w 16-w 17)
          let lower : Int :=
            (220:Int)*(w 0+w 1+w 12+w 16+w 21) +
            (66:Int)*(w 2+w 5+w 10+w 16+w 20) +
            (66:Int)*(w 2+w 5+w 11+w 15+w 20) +
            (22:Int)*(w 2+w 7+w 10+w 14+w 20) +
            (22:Int)*(w 2+w 8+w 9+w 17+w 19) +
            (44:Int)*(w 2+w 8+w 12+w 15+w 18) +
            (66:Int)*(w 3+w 6+w 9+w 14+w 20) +
            (22:Int)*(w 3+w 6+w 10+w 14+w 19) +
            (44:Int)*(w 3+w 6+w 11+w 15+w 18) +
            (22:Int)*(w 3+w 7+w 10+w 15+w 18) +
            (66:Int)*(w 3+w 7+w 11+w 14+w 18) +
            (44:Int)*(w 4+w 6+w 8+w 17+w 19) +
            (132:Int)*(w 4+w 7+w 9+w 13+w 19) +
            (44:Int)*(w 4+w 8+w 10+w 15+w 17) +
            (44:Int)*(w 5+w 6+w 10+w 14+w 18) +
            (44:Int)*(w 5+w 8+w 11+w 13+w 17)
          have hpos : 0 ≤ upper := by
            dsimp only [upper]
            repeat' first
              | exact Int.mul_nonneg (by decide) hsum
              | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
              | apply Int.add_nonneg
              | decide
          have n1045 : (w 0+w 1+w 12+w 16+w 21)<0 := by omega
          have n12709 : (w 2+w 5+w 10+w 16+w 20)<0 := by omega
          have n12749 : (w 2+w 5+w 11+w 15+w 20)<0 := by omega
          have n13517 : (w 2+w 7+w 10+w 14+w 20)<0 := by omega
          have n13762 : (w 2+w 8+w 9+w 17+w 19)<0 := by omega
          have n13888 : (w 2+w 8+w 12+w 15+w 18)<0 := by omega
          have n16158 : (w 3+w 6+w 9+w 14+w 20)<0 := by omega
          have n16212 : (w 3+w 6+w 10+w 14+w 19)<0 := by omega
          have n16262 : (w 3+w 6+w 11+w 15+w 18)<0 := by omega
          have n16581 : (w 3+w 7+w 10+w 15+w 18)<0 := by omega
          have n16620 : (w 3+w 7+w 11+w 14+w 18)<0 := by omega
          have n18486 : (w 4+w 6+w 8+w 17+w 19)<0 := by omega
          have n18894 : (w 4+w 7+w 9+w 13+w 19)<0 := by omega
          have n19246 : (w 4+w 8+w 10+w 15+w 17)<0 := by omega
          have n20411 : (w 5+w 6+w 10+w 14+w 18)<0 := by omega
          have n21098 : (w 5+w 8+w 11+w 13+w 17)<0 := by omega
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
        have neg4831 : (w 0+w 7+w 11+w 13+w 17) < 0 := Int.lt_of_not_ge h4831
        have known0 : ∀ t ∈ ([[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg8413 := forced_negative_fast hs hno [[0,6,9,14,18]] [1,4,14,19,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8413
        have neg12655 := forced_negative_fast hs hno [[0,6,9,14,18]] [2,5,9,16,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12655
        have known1 : ∀ t ∈ ([] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
          simp
        have neg13159 := forced_negative_fast hs hno [] [2,6,10,15,20] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13159
        have known2 : ∀ t ∈ ([[0,3,8,15,20]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg13239 := forced_negative_fast hs hno [[0,3,8,15,20]] [2,6,12,15,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13239
        have neg15162 := forced_negative_fast hs hno [[0,6,9,14,18]] [3,4,9,18,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15162
        have neg15210 := forced_negative_fast hs hno [[0,6,9,14,18]] [3,4,10,16,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15210
        have neg15649 := forced_negative_fast hs hno [[0,6,9,14,18]] [3,5,8,16,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15649
        have neg15714 := forced_negative_fast hs hno [[0,6,9,14,18]] [3,5,9,16,20] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15714
        have neg16218 := forced_negative_fast hs hno [] [3,6,10,15,19] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16218
        have known3 : ∀ t ∈ ([[0,3,8,15,20],[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg18100 := forced_negative_fast hs hno [[0,3,8,15,20],[0,6,9,14,18]] [4,5,9,18,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18100
        have neg18543 := forced_negative_fast hs hno [[0,3,8,15,20]] [4,6,9,15,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18543
        have neg19447 := forced_negative_fast hs hno [[0,3,8,15,20],[0,6,9,14,18]] [4,9,10,12,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19447
        let upper : Int :=
          (440:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
          (330:Int)*(w 0-w 1) +
          (330:Int)*(w 7-w 8) +
          (330:Int)*(w 11-w 12) +
          (330:Int)*(w 13-w 14) +
          (330:Int)*(w 17-w 18) +
          (44:Int)*(w 18-w 19)
        let lower : Int :=
          (770:Int)*(w 0+w 7+w 11+w 13+w 17) +
          (110:Int)*(w 1+w 4+w 14+w 19+w 21) +
          (66:Int)*(w 2+w 5+w 9+w 16+w 21) +
          (286:Int)*(w 2+w 6+w 10+w 15+w 20) +
          (88:Int)*(w 2+w 6+w 12+w 15+w 19) +
          (44:Int)*(w 3+w 4+w 9+w 18+w 21) +
          (110:Int)*(w 3+w 4+w 10+w 16+w 21) +
          (110:Int)*(w 3+w 5+w 8+w 16+w 21) +
          (154:Int)*(w 3+w 5+w 9+w 16+w 20) +
          (22:Int)*(w 3+w 6+w 10+w 15+w 19) +
          (110:Int)*(w 4+w 5+w 9+w 18+w 19) +
          (44:Int)*(w 4+w 6+w 9+w 15+w 19) +
          (22:Int)*(w 4+w 9+w 10+w 12+w 19)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n4831 : (w 0+w 7+w 11+w 13+w 17)<0 := by omega
        have n8413 : (w 1+w 4+w 14+w 19+w 21)<0 := by omega
        have n12655 : (w 2+w 5+w 9+w 16+w 21)<0 := by omega
        have n13159 : (w 2+w 6+w 10+w 15+w 20)<0 := by omega
        have n13239 : (w 2+w 6+w 12+w 15+w 19)<0 := by omega
        have n15162 : (w 3+w 4+w 9+w 18+w 21)<0 := by omega
        have n15210 : (w 3+w 4+w 10+w 16+w 21)<0 := by omega
        have n15649 : (w 3+w 5+w 8+w 16+w 21)<0 := by omega
        have n15714 : (w 3+w 5+w 9+w 16+w 20)<0 := by omega
        have n16218 : (w 3+w 6+w 10+w 15+w 19)<0 := by omega
        have n18100 : (w 4+w 5+w 9+w 18+w 19)<0 := by omega
        have n18543 : (w 4+w 6+w 9+w 15+w 19)<0 := by omega
        have n19447 : (w 4+w 9+w 10+w 12+w 19)<0 := by omega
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
      have neg2622 : (w 0+w 3+w 8+w 15+w 20) < 0 := Int.lt_of_not_ge h2622
      have known0 : ∀ t ∈ ([[0,6,9,14,18]] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg8919 := forced_negative_fast hs hno [[0,6,9,14,18]] [1,5,12,17,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8919
      have known1 : ∀ t ∈ ([] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
        simp
      have neg10270 := forced_negative_fast hs hno [] [1,9,13,17,19] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg10270
      have neg13154 := forced_negative_fast hs hno [] [2,6,10,14,21] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13154
      have neg13208 := forced_negative_fast hs hno [] [2,6,11,16,19] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13208
      have neg13527 := forced_negative_fast hs hno [] [2,7,10,16,19] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13527
      have neg14067 := forced_negative_fast hs hno [] [2,9,11,14,19] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14067
      have neg19670 := forced_negative_fast hs hno [[0,6,9,14,18]] [4,10,11,14,17] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19670
      have neg20492 := forced_negative_fast hs hno [] [5,6,12,14,18] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20492
      have neg20849 := forced_negative_fast hs hno [[0,6,9,14,18]] [5,7,12,13,18] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20849
      have neg21519 := forced_negative_fast hs hno [[0,6,9,14,18]] [5,10,12,13,17] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21519
      have neg22178 := forced_negative_fast hs hno [[0,6,9,14,18]] [6,7,11,13,18] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22178
      let upper : Int :=
        (220:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
        (154:Int)*(w 0-w 1) +
        (154:Int)*(w 3-w 4) +
        (154:Int)*(w 8-w 9) +
        (22:Int)*(w 9-w 10) +
        (154:Int)*(w 15-w 16) +
        (66:Int)*(w 16-w 17) +
        (154:Int)*(w 20-w 21)
      let lower : Int :=
        (374:Int)*(w 0+w 3+w 8+w 15+w 20) +
        (22:Int)*(w 1+w 5+w 12+w 17+w 21) +
        (44:Int)*(w 1+w 9+w 13+w 17+w 19) +
        (44:Int)*(w 2+w 6+w 10+w 14+w 21) +
        (66:Int)*(w 2+w 6+w 11+w 16+w 19) +
        (66:Int)*(w 2+w 7+w 10+w 16+w 19) +
        (44:Int)*(w 2+w 9+w 11+w 14+w 19) +
        (66:Int)*(w 4+w 10+w 11+w 14+w 17) +
        (66:Int)*(w 5+w 6+w 12+w 14+w 18) +
        (110:Int)*(w 5+w 7+w 12+w 13+w 18) +
        (22:Int)*(w 5+w 10+w 12+w 13+w 17) +
        (44:Int)*(w 6+w 7+w 11+w 13+w 18)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n2622 : (w 0+w 3+w 8+w 15+w 20)<0 := by omega
      have n8919 : (w 1+w 5+w 12+w 17+w 21)<0 := by omega
      have n10270 : (w 1+w 9+w 13+w 17+w 19)<0 := by omega
      have n13154 : (w 2+w 6+w 10+w 14+w 21)<0 := by omega
      have n13208 : (w 2+w 6+w 11+w 16+w 19)<0 := by omega
      have n13527 : (w 2+w 7+w 10+w 16+w 19)<0 := by omega
      have n14067 : (w 2+w 9+w 11+w 14+w 19)<0 := by omega
      have n19670 : (w 4+w 10+w 11+w 14+w 17)<0 := by omega
      have n20492 : (w 5+w 6+w 12+w 14+w 18)<0 := by omega
      have n20849 : (w 5+w 7+w 12+w 13+w 18)<0 := by omega
      have n21519 : (w 5+w 10+w 12+w 13+w 17)<0 := by omega
      have n22178 : (w 6+w 7+w 11+w 13+w 18)<0 := by omega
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
    have neg4375 : (w 0+w 6+w 9+w 14+w 18) < 0 := Int.lt_of_not_ge h4375
    have known0 : ∀ t ∈ ([] : List (List (Fin 22))), 0 ≤ subsetSum w t := by
      simp
    have neg8947 := forced_negative_fast hs hno [] [1,5,13,17,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8947
    have neg12199 := forced_negative_fast hs hno [] [2,4,11,17,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12199
    have neg12231 := forced_negative_fast hs hno [] [2,4,12,16,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12231
    have neg12754 := forced_negative_fast hs hno [] [2,5,11,16,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12754
    have neg12813 := forced_negative_fast hs hno [] [2,5,13,15,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg12813
    have neg13877 := forced_negative_fast hs hno [] [2,8,12,13,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13877
    have neg15255 := forced_negative_fast hs hno [] [3,4,11,16,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15255
    have neg15294 := forced_negative_fast hs hno [] [3,4,12,17,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15294
    have neg15653 := forced_negative_fast hs hno [] [3,5,8,17,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15653
    have neg15833 := forced_negative_fast hs hno [] [3,5,12,13,21] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15833
    have neg16570 := forced_negative_fast hs hno [] [3,7,10,13,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16570
    have neg16900 := forced_negative_fast hs hno [] [3,8,11,13,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16900
    have neg19296 := forced_negative_fast hs hno [] [4,8,11,16,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19296
    let upper : Int :=
      (220:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + 0)))))))))))))))))))))) +
      (198:Int)*(w 0-w 1) +
      (198:Int)*(w 6-w 7) +
      (198:Int)*(w 9-w 10) +
      (198:Int)*(w 14-w 15) +
      (198:Int)*(w 18-w 19)
    let lower : Int :=
      (418:Int)*(w 0+w 6+w 9+w 14+w 18) +
      (22:Int)*(w 1+w 5+w 13+w 17+w 21) +
      (22:Int)*(w 2+w 4+w 11+w 17+w 21) +
      (44:Int)*(w 2+w 4+w 12+w 16+w 21) +
      (66:Int)*(w 2+w 5+w 11+w 16+w 20) +
      (22:Int)*(w 2+w 5+w 13+w 15+w 20) +
      (66:Int)*(w 2+w 8+w 12+w 13+w 20) +
      (22:Int)*(w 3+w 4+w 11+w 16+w 21) +
      (44:Int)*(w 3+w 4+w 12+w 17+w 20) +
      (44:Int)*(w 3+w 5+w 8+w 17+w 21) +
      (66:Int)*(w 3+w 5+w 12+w 13+w 21) +
      (22:Int)*(w 3+w 7+w 10+w 13+w 20) +
      (22:Int)*(w 3+w 8+w 11+w 13+w 19) +
      (88:Int)*(w 4+w 8+w 11+w 16+w 17)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n4375 : (w 0+w 6+w 9+w 14+w 18)<0 := by omega
    have n8947 : (w 1+w 5+w 13+w 17+w 21)<0 := by omega
    have n12199 : (w 2+w 4+w 11+w 17+w 21)<0 := by omega
    have n12231 : (w 2+w 4+w 12+w 16+w 21)<0 := by omega
    have n12754 : (w 2+w 5+w 11+w 16+w 20)<0 := by omega
    have n12813 : (w 2+w 5+w 13+w 15+w 20)<0 := by omega
    have n13877 : (w 2+w 8+w 12+w 13+w 20)<0 := by omega
    have n15255 : (w 3+w 4+w 11+w 16+w 21)<0 := by omega
    have n15294 : (w 3+w 4+w 12+w 17+w 20)<0 := by omega
    have n15653 : (w 3+w 5+w 8+w 17+w 21)<0 := by omega
    have n15833 : (w 3+w 5+w 12+w 13+w 21)<0 := by omega
    have n16570 : (w 3+w 7+w 10+w 13+w 20)<0 := by omega
    have n16900 : (w 3+w 8+w 11+w 13+w 19)<0 := by omega
    have n19296 : (w 4+w 8+w 11+w 16+w 17)<0 := by omega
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
