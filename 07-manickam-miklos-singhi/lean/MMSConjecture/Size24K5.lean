import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_24_5 : MMSHolds 24 5 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) at hsum
  by_cases h5491 : 0 ≤ (w 0+w 5+w 10+w 17+w 21)
  ·
    by_cases h7292 : 0 ≤ (w 0+w 8+w 12+w 15+w 19)
    ·
      by_cases h5409 : 0 ≤ (w 0+w 5+w 9+w 16+w 23)
      ·
        by_cases h4807 : 0 ≤ (w 0+w 4+w 12+w 19+w 23)
        ·
          by_cases h7754 : 0 ≤ (w 0+w 9+w 14+w 17+w 23)
          ·
            by_cases h8640 : 0 ≤ (w 0+w 13+w 19+w 22+w 23)
            ·
              have known0 : ∀ t ∈ ([] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
                simp
              have neg8854 := forced_negative_fast hs hno [] [0,20,21,22,23] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg8854
              have known1 : ∀ t ∈ ([[0,13,19,22,23]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                subst t
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg13245 := forced_negative_fast hs hno [[0,13,19,22,23]] [1,6,8,10,12] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13245
              have neg16407 := forced_negative_fast hs hno [[0,13,19,22,23]] [2,3,5,10,15] known1 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg16407
              let upper : Int :=
                (120:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) +
                (264:Int)*(w 1-w 2) +
                (216:Int)*(w 2-w 3) +
                (168:Int)*(w 3-w 4) +
                (48:Int)*(w 4-w 5) +
                (264:Int)*(w 6-w 7) +
                (144:Int)*(w 7-w 8) +
                (408:Int)*(w 8-w 9) +
                (288:Int)*(w 9-w 10) +
                (624:Int)*(w 10-w 11) +
                (504:Int)*(w 11-w 12) +
                (768:Int)*(w 12-w 13) +
                (648:Int)*(w 13-w 14) +
                (528:Int)*(w 14-w 15) +
                (480:Int)*(w 15-w 16) +
                (360:Int)*(w 16-w 17) +
                (240:Int)*(w 17-w 18) +
                (120:Int)*(w 18-w 19)
              let lower : Int :=
                (120:Int)*(w 0+w 20+w 21+w 22+w 23) +
                (384:Int)*(w 1+w 6+w 8+w 10+w 12) +
                (72:Int)*(w 2+w 3+w 5+w 10+w 15)
              have hpos : 0 ≤ upper := by
                dsimp only [upper]
                repeat' first
                  | exact Int.mul_nonneg (by decide) hsum
                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                  | apply Int.add_nonneg
                  | decide
              have n8854 : (w 0+w 20+w 21+w 22+w 23)<0 := by omega
              have n13245 : (w 1+w 6+w 8+w 10+w 12)<0 := by omega
              have n16407 : (w 2+w 3+w 5+w 10+w 15)<0 := by omega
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
              have neg8640 : (w 0+w 13+w 19+w 22+w 23) < 0 := Int.lt_of_not_ge h8640
              have known0 : ∀ t ∈ ([[0,4,12,19,23],[0,9,14,17,23]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
                intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
                rcases ht with rfl|rfl
                all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
              have neg13601 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [1,6,12,16,21] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13601
              have neg14046 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [1,7,10,17,21] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14046
              have neg14106 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [1,7,11,16,21] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14106
              have neg14554 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [1,8,11,15,21] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14554
              have neg18034 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [2,4,11,16,20] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18034
              have neg18699 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [2,5,9,15,20] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18699
              have neg18783 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [2,5,10,16,19] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18783
              have neg20073 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [2,7,11,14,18] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20073
              have neg23445 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [3,5,8,14,20] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23445
              have neg24214 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [3,6,9,14,18] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24214
              have neg24299 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [3,6,10,15,17] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24299
              have neg24691 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [3,7,8,15,18] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24691
              have neg27418 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [4,5,9,15,18] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg27418
              have neg28774 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [4,7,11,12,17] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28774
              have neg29163 := forced_negative_fast hs hno [[0,4,12,19,23],[0,9,14,17,23]] [4,8,10,12,17] known0 (by simp) (by decide)
              simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29163
              let upper : Int :=
                (240:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) +
                (24:Int)*(w 19-w 20)
              let lower : Int :=
                (240:Int)*(w 0+w 13+w 19+w 22+w 23) +
                (96:Int)*(w 1+w 6+w 12+w 16+w 21) +
                (48:Int)*(w 1+w 7+w 10+w 17+w 21) +
                (72:Int)*(w 1+w 7+w 11+w 16+w 21) +
                (24:Int)*(w 1+w 8+w 11+w 15+w 21) +
                (48:Int)*(w 2+w 4+w 11+w 16+w 20) +
                (96:Int)*(w 2+w 5+w 9+w 15+w 20) +
                (24:Int)*(w 2+w 5+w 10+w 16+w 19) +
                (72:Int)*(w 2+w 7+w 11+w 14+w 18) +
                (72:Int)*(w 3+w 5+w 8+w 14+w 20) +
                (96:Int)*(w 3+w 6+w 9+w 14+w 18) +
                (48:Int)*(w 3+w 6+w 10+w 15+w 17) +
                (24:Int)*(w 3+w 7+w 8+w 15+w 18) +
                (48:Int)*(w 4+w 5+w 9+w 15+w 18) +
                (24:Int)*(w 4+w 7+w 11+w 12+w 17) +
                (120:Int)*(w 4+w 8+w 10+w 12+w 17)
              have hpos : 0 ≤ upper := by
                dsimp only [upper]
                repeat' first
                  | exact Int.mul_nonneg (by decide) hsum
                  | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                  | apply Int.add_nonneg
                  | decide
              have n8640 : (w 0+w 13+w 19+w 22+w 23)<0 := by omega
              have n13601 : (w 1+w 6+w 12+w 16+w 21)<0 := by omega
              have n14046 : (w 1+w 7+w 10+w 17+w 21)<0 := by omega
              have n14106 : (w 1+w 7+w 11+w 16+w 21)<0 := by omega
              have n14554 : (w 1+w 8+w 11+w 15+w 21)<0 := by omega
              have n18034 : (w 2+w 4+w 11+w 16+w 20)<0 := by omega
              have n18699 : (w 2+w 5+w 9+w 15+w 20)<0 := by omega
              have n18783 : (w 2+w 5+w 10+w 16+w 19)<0 := by omega
              have n20073 : (w 2+w 7+w 11+w 14+w 18)<0 := by omega
              have n23445 : (w 3+w 5+w 8+w 14+w 20)<0 := by omega
              have n24214 : (w 3+w 6+w 9+w 14+w 18)<0 := by omega
              have n24299 : (w 3+w 6+w 10+w 15+w 17)<0 := by omega
              have n24691 : (w 3+w 7+w 8+w 15+w 18)<0 := by omega
              have n27418 : (w 4+w 5+w 9+w 15+w 18)<0 := by omega
              have n28774 : (w 4+w 7+w 11+w 12+w 17)<0 := by omega
              have n29163 : (w 4+w 8+w 10+w 12+w 17)<0 := by omega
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
            have neg7754 : (w 0+w 9+w 14+w 17+w 23) < 0 := Int.lt_of_not_ge h7754
            have known0 : ∀ t ∈ ([[0,4,12,19,23]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              subst t
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg14173 := forced_negative_fast hs hno [[0,4,12,19,23]] [1,7,12,18,22] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14173
            have known1 : ∀ t ∈ ([[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg14217 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [1,7,13,18,21] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14217
            have neg14631 := forced_negative_fast hs hno [[0,4,12,19,23]] [1,8,12,19,21] known0 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14631
            have known2 : ∀ t ∈ ([[0,4,12,19,23],[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl|rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg18102 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [2,4,12,18,22] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18102
            have neg18845 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [2,5,11,15,22] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18845
            have known3 : ∀ t ∈ ([[0,4,12,19,23],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
              intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
              rcases ht with rfl|rfl
              all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
            have neg18906 := forced_negative_fast hs hno [[0,4,12,19,23],[0,8,12,15,19]] [2,5,12,16,21] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18906
            have neg19530 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [2,6,11,16,20] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19530
            have neg23688 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [3,5,11,15,20] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23688
            have neg24141 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [3,6,8,16,21] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24141
            have neg24308 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [3,6,10,16,19] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24308
            have neg28161 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,8,12,15,19]] [4,6,10,13,20] known1 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28161
            have neg28569 := forced_negative_fast hs hno [[0,4,12,19,23],[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [4,7,8,15,20] known2 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28569
            have neg29175 := forced_negative_fast hs hno [[0,4,12,19,23],[0,8,12,15,19]] [4,8,10,13,19] known3 (by simp) (by decide)
            simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29175
            let upper : Int :=
              (120:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0))))))))))))))))))))))))
            let lower : Int :=
              (120:Int)*(w 0+w 9+w 14+w 17+w 23) +
              (48:Int)*(w 1+w 7+w 12+w 18+w 22) +
              (48:Int)*(w 1+w 7+w 13+w 18+w 21) +
              (24:Int)*(w 1+w 8+w 12+w 19+w 21) +
              (24:Int)*(w 2+w 4+w 12+w 18+w 22) +
              (48:Int)*(w 2+w 5+w 11+w 15+w 22) +
              (24:Int)*(w 2+w 5+w 12+w 16+w 21) +
              (24:Int)*(w 2+w 6+w 11+w 16+w 20) +
              (48:Int)*(w 3+w 5+w 11+w 15+w 20) +
              (24:Int)*(w 3+w 6+w 8+w 16+w 21) +
              (48:Int)*(w 3+w 6+w 10+w 16+w 19) +
              (24:Int)*(w 4+w 6+w 10+w 13+w 20) +
              (24:Int)*(w 4+w 7+w 8+w 15+w 20) +
              (48:Int)*(w 4+w 8+w 10+w 13+w 19)
            have hpos : 0 ≤ upper := by
              dsimp only [upper]
              repeat' first
                | exact Int.mul_nonneg (by decide) hsum
                | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
                | apply Int.add_nonneg
                | decide
            have n7754 : (w 0+w 9+w 14+w 17+w 23)<0 := by omega
            have n14173 : (w 1+w 7+w 12+w 18+w 22)<0 := by omega
            have n14217 : (w 1+w 7+w 13+w 18+w 21)<0 := by omega
            have n14631 : (w 1+w 8+w 12+w 19+w 21)<0 := by omega
            have n18102 : (w 2+w 4+w 12+w 18+w 22)<0 := by omega
            have n18845 : (w 2+w 5+w 11+w 15+w 22)<0 := by omega
            have n18906 : (w 2+w 5+w 12+w 16+w 21)<0 := by omega
            have n19530 : (w 2+w 6+w 11+w 16+w 20)<0 := by omega
            have n23688 : (w 3+w 5+w 11+w 15+w 20)<0 := by omega
            have n24141 : (w 3+w 6+w 8+w 16+w 21)<0 := by omega
            have n24308 : (w 3+w 6+w 10+w 16+w 19)<0 := by omega
            have n28161 : (w 4+w 6+w 10+w 13+w 20)<0 := by omega
            have n28569 : (w 4+w 7+w 8+w 15+w 20)<0 := by omega
            have n29175 : (w 4+w 8+w 10+w 13+w 19)<0 := by omega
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
          have neg4807 : (w 0+w 4+w 12+w 19+w 23) < 0 := Int.lt_of_not_ge h4807
          have known0 : ∀ t ∈ ([[0,5,9,16,23],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg13694 := forced_negative_fast hs hno [[0,5,9,16,23],[0,8,12,15,19]] [1,6,14,18,22] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13694
          have known1 : ∀ t ∈ ([[0,5,9,16,23]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            subst t
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg14668 := forced_negative_fast hs hno [[0,5,9,16,23]] [1,8,13,17,22] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14668
          have known2 : ∀ t ∈ ([[0,5,9,16,23],[0,5,10,17,21]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg15026 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21]] [1,9,13,16,22] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15026
          have neg15067 := forced_negative_fast hs hno [[0,5,9,16,23]] [1,9,14,17,21] known1 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15067
          have neg18957 := forced_negative_fast hs hno [[0,5,9,16,23],[0,8,12,15,19]] [2,5,13,17,21] known0 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18957
          have known3 : ∀ t ∈ ([[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
            intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
            rcases ht with rfl|rfl|rfl
            all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
          have neg19466 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [2,6,10,16,22] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19466
          have neg20084 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [2,7,11,15,21] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20084
          have neg20096 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [2,7,11,17,20] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20096
          have neg24232 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [3,6,9,16,21] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24232
          have neg24309 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [3,6,10,16,20] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24309
          have neg24862 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [3,7,10,15,20] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24862
          have neg25845 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21]] [3,9,13,15,18] known2 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25845
          have neg31712 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [5,7,9,14,20] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg31712
          have neg32251 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [5,8,10,15,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg32251
          have neg32309 := forced_negative_fast hs hno [[0,5,9,16,23],[0,5,10,17,21],[0,8,12,15,19]] [5,8,11,14,18] known3 (by simp) (by decide)
          simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg32309
          let upper : Int :=
            (120:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0))))))))))))))))))))))))
          let lower : Int :=
            (120:Int)*(w 0+w 4+w 12+w 19+w 23) +
            (24:Int)*(w 1+w 6+w 14+w 18+w 22) +
            (48:Int)*(w 1+w 8+w 13+w 17+w 22) +
            (24:Int)*(w 1+w 9+w 13+w 16+w 22) +
            (24:Int)*(w 1+w 9+w 14+w 17+w 21) +
            (24:Int)*(w 2+w 5+w 13+w 17+w 21) +
            (24:Int)*(w 2+w 6+w 10+w 16+w 22) +
            (48:Int)*(w 2+w 7+w 11+w 15+w 21) +
            (24:Int)*(w 2+w 7+w 11+w 17+w 20) +
            (24:Int)*(w 3+w 6+w 9+w 16+w 21) +
            (48:Int)*(w 3+w 6+w 10+w 16+w 20) +
            (24:Int)*(w 3+w 7+w 10+w 15+w 20) +
            (24:Int)*(w 3+w 9+w 13+w 15+w 18) +
            (24:Int)*(w 5+w 7+w 9+w 14+w 20) +
            (24:Int)*(w 5+w 8+w 10+w 15+w 18) +
            (48:Int)*(w 5+w 8+w 11+w 14+w 18)
          have hpos : 0 ≤ upper := by
            dsimp only [upper]
            repeat' first
              | exact Int.mul_nonneg (by decide) hsum
              | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
              | apply Int.add_nonneg
              | decide
          have n4807 : (w 0+w 4+w 12+w 19+w 23)<0 := by omega
          have n13694 : (w 1+w 6+w 14+w 18+w 22)<0 := by omega
          have n14668 : (w 1+w 8+w 13+w 17+w 22)<0 := by omega
          have n15026 : (w 1+w 9+w 13+w 16+w 22)<0 := by omega
          have n15067 : (w 1+w 9+w 14+w 17+w 21)<0 := by omega
          have n18957 : (w 2+w 5+w 13+w 17+w 21)<0 := by omega
          have n19466 : (w 2+w 6+w 10+w 16+w 22)<0 := by omega
          have n20084 : (w 2+w 7+w 11+w 15+w 21)<0 := by omega
          have n20096 : (w 2+w 7+w 11+w 17+w 20)<0 := by omega
          have n24232 : (w 3+w 6+w 9+w 16+w 21)<0 := by omega
          have n24309 : (w 3+w 6+w 10+w 16+w 20)<0 := by omega
          have n24862 : (w 3+w 7+w 10+w 15+w 20)<0 := by omega
          have n25845 : (w 3+w 9+w 13+w 15+w 18)<0 := by omega
          have n31712 : (w 5+w 7+w 9+w 14+w 20)<0 := by omega
          have n32251 : (w 5+w 8+w 10+w 15+w 18)<0 := by omega
          have n32309 : (w 5+w 8+w 11+w 14+w 18)<0 := by omega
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
        have neg5409 : (w 0+w 5+w 9+w 16+w 23) < 0 := Int.lt_of_not_ge h5409
        have known0 : ∀ t ∈ ([[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg13698 := forced_negative_fast hs hno [[0,8,12,15,19]] [1,6,14,19,22] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13698
        have neg14218 := forced_negative_fast hs hno [[0,8,12,15,19]] [1,7,13,18,22] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14218
        have known1 : ∀ t ∈ ([] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
          simp
        have neg15326 := forced_negative_fast hs hno [] [1,10,13,19,21] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15326
        have neg15358 := forced_negative_fast hs hno [] [1,10,14,18,21] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg15358
        have known2 : ∀ t ∈ ([[0,5,10,17,21],[0,8,12,15,19]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg18211 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [2,4,15,18,22] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18211
        have neg19592 := forced_negative_fast hs hno [[0,8,12,15,19]] [2,6,12,17,21] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19592
        have known3 : ∀ t ∈ ([[0,5,10,17,21]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg20606 := forced_negative_fast hs hno [[0,5,10,17,21]] [2,8,12,17,20] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20606
        have neg21300 := forced_negative_fast hs hno [[0,5,10,17,21]] [2,10,13,17,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21300
        have neg24369 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [3,6,11,15,21] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24369
        have neg24381 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [3,6,11,17,20] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24381
        have neg24928 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [3,7,11,15,20] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24928
        have neg25395 := forced_negative_fast hs hno [[0,5,10,17,21]] [3,8,11,17,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25395
        have neg25801 := forced_negative_fast hs hno [[0,5,10,17,21]] [3,9,12,15,19] known3 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25801
        have neg29185 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [4,8,10,14,20] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29185
        have neg29305 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [4,8,12,14,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29305
        have neg29614 := forced_negative_fast hs hno [[0,5,10,17,21],[0,8,12,15,19]] [4,9,11,14,19] known2 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29614
        let upper : Int :=
          (240:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) +
          (48:Int)*(w 9-w 10)
        let lower : Int :=
          (240:Int)*(w 0+w 5+w 9+w 16+w 23) +
          (24:Int)*(w 1+w 6+w 14+w 19+w 22) +
          (168:Int)*(w 1+w 7+w 13+w 18+w 22) +
          (24:Int)*(w 1+w 10+w 13+w 19+w 21) +
          (24:Int)*(w 1+w 10+w 14+w 18+w 21) +
          (48:Int)*(w 2+w 4+w 15+w 18+w 22) +
          (96:Int)*(w 2+w 6+w 12+w 17+w 21) +
          (48:Int)*(w 2+w 8+w 12+w 17+w 20) +
          (48:Int)*(w 2+w 10+w 13+w 17+w 19) +
          (96:Int)*(w 3+w 6+w 11+w 15+w 21) +
          (24:Int)*(w 3+w 6+w 11+w 17+w 20) +
          (72:Int)*(w 3+w 7+w 11+w 15+w 20) +
          (24:Int)*(w 3+w 8+w 11+w 17+w 19) +
          (24:Int)*(w 3+w 9+w 12+w 15+w 19) +
          (96:Int)*(w 4+w 8+w 10+w 14+w 20) +
          (72:Int)*(w 4+w 8+w 12+w 14+w 19) +
          (24:Int)*(w 4+w 9+w 11+w 14+w 19)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n5409 : (w 0+w 5+w 9+w 16+w 23)<0 := by omega
        have n13698 : (w 1+w 6+w 14+w 19+w 22)<0 := by omega
        have n14218 : (w 1+w 7+w 13+w 18+w 22)<0 := by omega
        have n15326 : (w 1+w 10+w 13+w 19+w 21)<0 := by omega
        have n15358 : (w 1+w 10+w 14+w 18+w 21)<0 := by omega
        have n18211 : (w 2+w 4+w 15+w 18+w 22)<0 := by omega
        have n19592 : (w 2+w 6+w 12+w 17+w 21)<0 := by omega
        have n20606 : (w 2+w 8+w 12+w 17+w 20)<0 := by omega
        have n21300 : (w 2+w 10+w 13+w 17+w 19)<0 := by omega
        have n24369 : (w 3+w 6+w 11+w 15+w 21)<0 := by omega
        have n24381 : (w 3+w 6+w 11+w 17+w 20)<0 := by omega
        have n24928 : (w 3+w 7+w 11+w 15+w 20)<0 := by omega
        have n25395 : (w 3+w 8+w 11+w 17+w 19)<0 := by omega
        have n25801 : (w 3+w 9+w 12+w 15+w 19)<0 := by omega
        have n29185 : (w 4+w 8+w 10+w 14+w 20)<0 := by omega
        have n29305 : (w 4+w 8+w 12+w 14+w 19)<0 := by omega
        have n29614 : (w 4+w 9+w 11+w 14+w 19)<0 := by omega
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
      have neg7292 : (w 0+w 8+w 12+w 15+w 19) < 0 := Int.lt_of_not_ge h7292
      have known0 : ∀ t ∈ ([] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
        simp
      have neg13022 := forced_negative_fast hs hno [] [1,5,14,20,23] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13022
      have neg13659 := forced_negative_fast hs hno [] [1,6,13,18,23] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg13659
      have neg18859 := forced_negative_fast hs hno [] [2,5,11,17,23] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18859
      have neg20032 := forced_negative_fast hs hno [] [2,7,10,17,22] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20032
      have neg20102 := forced_negative_fast hs hno [] [2,7,11,18,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20102
      have known1 : ∀ t ∈ ([[0,5,10,17,21]] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg20196 := forced_negative_fast hs hno [[0,5,10,17,21]] [2,7,13,17,20] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20196
      have neg22893 := forced_negative_fast hs hno [[0,5,10,17,21]] [3,4,11,18,23] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg22893
      have neg23642 := forced_negative_fast hs hno [] [3,5,10,18,22] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23642
      have neg23802 := forced_negative_fast hs hno [] [3,5,13,17,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg23802
      have neg24376 := forced_negative_fast hs hno [] [3,6,11,16,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24376
      have neg24870 := forced_negative_fast hs hno [] [3,7,10,16,21] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24870
      have neg28119 := forced_negative_fast hs hno [[0,5,10,17,21]] [4,6,9,18,21] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28119
      have neg28172 := forced_negative_fast hs hno [[0,5,10,17,21]] [4,6,10,14,22] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28172
      have neg28654 := forced_negative_fast hs hno [[0,5,10,17,21]] [4,7,9,14,22] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28654
      let upper : Int :=
        (120:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) +
        (72:Int)*(w 0-w 1) +
        (72:Int)*(w 8-w 9) +
        (72:Int)*(w 12-w 13) +
        (24:Int)*(w 13-w 14) +
        (72:Int)*(w 15-w 16) +
        (72:Int)*(w 19-w 20)
      let lower : Int :=
        (192:Int)*(w 0+w 8+w 12+w 15+w 19) +
        (24:Int)*(w 1+w 5+w 14+w 20+w 23) +
        (24:Int)*(w 1+w 6+w 13+w 18+w 23) +
        (48:Int)*(w 2+w 5+w 11+w 17+w 23) +
        (24:Int)*(w 2+w 7+w 10+w 17+w 22) +
        (24:Int)*(w 2+w 7+w 11+w 18+w 21) +
        (24:Int)*(w 2+w 7+w 13+w 17+w 20) +
        (24:Int)*(w 3+w 4+w 11+w 18+w 23) +
        (24:Int)*(w 3+w 5+w 10+w 18+w 22) +
        (24:Int)*(w 3+w 5+w 13+w 17+w 21) +
        (24:Int)*(w 3+w 6+w 11+w 16+w 21) +
        (24:Int)*(w 3+w 7+w 10+w 16+w 21) +
        (24:Int)*(w 4+w 6+w 9+w 18+w 21) +
        (48:Int)*(w 4+w 6+w 10+w 14+w 22) +
        (24:Int)*(w 4+w 7+w 9+w 14+w 22)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n7292 : (w 0+w 8+w 12+w 15+w 19)<0 := by omega
      have n13022 : (w 1+w 5+w 14+w 20+w 23)<0 := by omega
      have n13659 : (w 1+w 6+w 13+w 18+w 23)<0 := by omega
      have n18859 : (w 2+w 5+w 11+w 17+w 23)<0 := by omega
      have n20032 : (w 2+w 7+w 10+w 17+w 22)<0 := by omega
      have n20102 : (w 2+w 7+w 11+w 18+w 21)<0 := by omega
      have n20196 : (w 2+w 7+w 13+w 17+w 20)<0 := by omega
      have n22893 : (w 3+w 4+w 11+w 18+w 23)<0 := by omega
      have n23642 : (w 3+w 5+w 10+w 18+w 22)<0 := by omega
      have n23802 : (w 3+w 5+w 13+w 17+w 21)<0 := by omega
      have n24376 : (w 3+w 6+w 11+w 16+w 21)<0 := by omega
      have n24870 : (w 3+w 7+w 10+w 16+w 21)<0 := by omega
      have n28119 : (w 4+w 6+w 9+w 18+w 21)<0 := by omega
      have n28172 : (w 4+w 6+w 10+w 14+w 22)<0 := by omega
      have n28654 : (w 4+w 7+w 9+w 14+w 22)<0 := by omega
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
    have neg5491 : (w 0+w 5+w 10+w 17+w 21) < 0 := Int.lt_of_not_ge h5491
    have known0 : ∀ t ∈ ([] : List (List (Fin 24))), 0 ≤ subsetSum w t := by
      simp
    have neg14169 := forced_negative_fast hs hno [] [1,7,12,17,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg14169
    have neg18152 := forced_negative_fast hs hno [] [2,4,13,19,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg18152
    have neg19581 := forced_negative_fast hs hno [] [2,6,12,15,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg19581
    have neg20086 := forced_negative_fast hs hno [] [2,7,11,15,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20086
    have neg20140 := forced_negative_fast hs hno [] [2,7,12,15,22] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20140
    have neg20178 := forced_negative_fast hs hno [] [2,7,13,14,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg20178
    have neg21009 := forced_negative_fast hs hno [] [2,9,13,16,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg21009
    have neg24990 := forced_negative_fast hs hno [] [3,7,12,16,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg24990
    have neg25438 := forced_negative_fast hs hno [] [3,8,12,15,20] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25438
    have neg25525 := forced_negative_fast hs hno [] [3,8,14,16,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg25525
    have neg28655 := forced_negative_fast hs hno [] [4,7,9,14,23] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg28655
    have neg29358 := forced_negative_fast hs hno [] [4,8,13,15,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29358
    have neg29677 := forced_negative_fast hs hno [] [4,9,12,15,19] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg29677
    let upper : Int :=
      (360:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + (w 19 + (w 20 + (w 21 + (w 22 + (w 23 + 0)))))))))))))))))))))))) +
      (336:Int)*(w 0-w 1) +
      (336:Int)*(w 5-w 6) +
      (336:Int)*(w 10-w 11) +
      (360:Int)*(w 17-w 18) +
      (336:Int)*(w 21-w 22)
    let lower : Int :=
      (696:Int)*(w 0+w 5+w 10+w 17+w 21) +
      (24:Int)*(w 1+w 7+w 12+w 17+w 23) +
      (72:Int)*(w 2+w 4+w 13+w 19+w 23) +
      (24:Int)*(w 2+w 6+w 12+w 15+w 23) +
      (24:Int)*(w 2+w 7+w 11+w 15+w 23) +
      (24:Int)*(w 2+w 7+w 12+w 15+w 22) +
      (72:Int)*(w 2+w 7+w 13+w 14+w 23) +
      (144:Int)*(w 2+w 9+w 13+w 16+w 20) +
      (72:Int)*(w 3+w 7+w 12+w 16+w 20) +
      (144:Int)*(w 3+w 8+w 12+w 15+w 20) +
      (144:Int)*(w 3+w 8+w 14+w 16+w 19) +
      (144:Int)*(w 4+w 7+w 9+w 14+w 23) +
      (72:Int)*(w 4+w 8+w 13+w 15+w 19) +
      (72:Int)*(w 4+w 9+w 12+w 15+w 19)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n5491 : (w 0+w 5+w 10+w 17+w 21)<0 := by omega
    have n14169 : (w 1+w 7+w 12+w 17+w 23)<0 := by omega
    have n18152 : (w 2+w 4+w 13+w 19+w 23)<0 := by omega
    have n19581 : (w 2+w 6+w 12+w 15+w 23)<0 := by omega
    have n20086 : (w 2+w 7+w 11+w 15+w 23)<0 := by omega
    have n20140 : (w 2+w 7+w 12+w 15+w 22)<0 := by omega
    have n20178 : (w 2+w 7+w 13+w 14+w 23)<0 := by omega
    have n21009 : (w 2+w 9+w 13+w 16+w 20)<0 := by omega
    have n24990 : (w 3+w 7+w 12+w 16+w 20)<0 := by omega
    have n25438 : (w 3+w 8+w 12+w 15+w 20)<0 := by omega
    have n25525 : (w 3+w 8+w 14+w 16+w 19)<0 := by omega
    have n28655 : (w 4+w 7+w 9+w 14+w 23)<0 := by omega
    have n29358 : (w 4+w 8+w 13+w 15+w 19)<0 := by omega
    have n29677 : (w 4+w 9+w 12+w 15+w 19)<0 := by omega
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
