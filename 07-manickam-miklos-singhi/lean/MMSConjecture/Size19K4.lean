import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_19_4 : MMSHolds 19 4 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + 0))))))))))))))))))) at hsum
  by_cases h678 : 0 ≤ (w 0+w 8+w 12+w 16)
  ·
    by_cases h792 : 0 ≤ (w 0+w 12+w 15+w 18)
    ·
      have known0 : ∀ t ∈ ([] : List (List (Fin 19))), 0 ≤ subsetSum w t := by
        simp
      have neg815 := forced_negative_fast hs hno [] [0,16,17,18] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg815
      have known1 : ∀ t ∈ ([[0,12,15,18]] : List (List (Fin 19))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg895 := forced_negative_fast hs hno [[0,12,15,18]] [1,2,9,14] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg895
      have neg979 := forced_negative_fast hs hno [[0,12,15,18]] [1,3,7,12] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg979
      let upper : Int :=
        (76:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + 0))))))))))))))))))) +
        (209:Int)*(w 1-w 2) +
        (285:Int)*(w 2-w 3) +
        (342:Int)*(w 3-w 4) +
        (266:Int)*(w 4-w 5) +
        (190:Int)*(w 5-w 6) +
        (114:Int)*(w 6-w 7) +
        (171:Int)*(w 7-w 8) +
        (95:Int)*(w 8-w 9) +
        (171:Int)*(w 9-w 10) +
        (95:Int)*(w 10-w 11) +
        (19:Int)*(w 11-w 12) +
        (76:Int)*(w 12-w 13) +
        (76:Int)*(w 14-w 15)
      let lower : Int :=
        (76:Int)*(w 0+w 16+w 17+w 18) +
        (152:Int)*(w 1+w 2+w 9+w 14) +
        (133:Int)*(w 1+w 3+w 7+w 12)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n815 : (w 0+w 16+w 17+w 18)<0 := by omega
      have n895 : (w 1+w 2+w 9+w 14)<0 := by omega
      have n979 : (w 1+w 3+w 7+w 12)<0 := by omega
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
      have neg792 : (w 0+w 12+w 15+w 18) < 0 := Int.lt_of_not_ge h792
      have known0 : ∀ t ∈ ([[0,8,12,16]] : List (List (Fin 19))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg1253 := forced_negative_fast hs hno [[0,8,12,16]] [1,6,11,17] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1253
      have neg1318 := forced_negative_fast hs hno [[0,8,12,16]] [1,7,13,16] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1318
      have neg1745 := forced_negative_fast hs hno [[0,8,12,16]] [2,5,11,15] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1745
      have neg1858 := forced_negative_fast hs hno [[0,8,12,16]] [2,7,10,14] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1858
      have neg2109 := forced_negative_fast hs hno [[0,8,12,16]] [3,4,9,17] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2109
      have neg2192 := forced_negative_fast hs hno [[0,8,12,16]] [3,5,10,14] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2192
      have neg2349 := forced_negative_fast hs hno [[0,8,12,16]] [3,8,9,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2349
      have neg2541 := forced_negative_fast hs hno [[0,8,12,16]] [4,5,8,16] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2541
      have neg2613 := forced_negative_fast hs hno [[0,8,12,16]] [4,6,9,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2613
      let upper : Int :=
        (76:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + 0))))))))))))))))))) +
        (19:Int)*(w 15-w 16)
      let lower : Int :=
        (76:Int)*(w 0+w 12+w 15+w 18) +
        (57:Int)*(w 1+w 6+w 11+w 17) +
        (19:Int)*(w 1+w 7+w 13+w 16) +
        (19:Int)*(w 2+w 5+w 11+w 15) +
        (57:Int)*(w 2+w 7+w 10+w 14) +
        (19:Int)*(w 3+w 4+w 9+w 17) +
        (19:Int)*(w 3+w 5+w 10+w 14) +
        (38:Int)*(w 3+w 8+w 9+w 13) +
        (38:Int)*(w 4+w 5+w 8+w 16) +
        (19:Int)*(w 4+w 6+w 9+w 13)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n792 : (w 0+w 12+w 15+w 18)<0 := by omega
      have n1253 : (w 1+w 6+w 11+w 17)<0 := by omega
      have n1318 : (w 1+w 7+w 13+w 16)<0 := by omega
      have n1745 : (w 2+w 5+w 11+w 15)<0 := by omega
      have n1858 : (w 2+w 7+w 10+w 14)<0 := by omega
      have n2109 : (w 3+w 4+w 9+w 17)<0 := by omega
      have n2192 : (w 3+w 5+w 10+w 14)<0 := by omega
      have n2349 : (w 3+w 8+w 9+w 13)<0 := by omega
      have n2541 : (w 4+w 5+w 8+w 16)<0 := by omega
      have n2613 : (w 4+w 6+w 9+w 13)<0 := by omega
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
    have neg678 : (w 0+w 8+w 12+w 16) < 0 := Int.lt_of_not_ge h678
    have known0 : ∀ t ∈ ([] : List (List (Fin 19))), 0 ≤ subsetSum w t := by
      simp
    have neg1264 := forced_negative_fast hs hno [] [1,6,13,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1264
    have neg1353 := forced_negative_fast hs hno [] [1,8,11,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1353
    have neg1741 := forced_negative_fast hs hno [] [2,5,10,18] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1741
    have neg1952 := forced_negative_fast hs hno [] [2,9,12,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1952
    have neg2125 := forced_negative_fast hs hno [] [3,4,11,18] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2125
    have neg2211 := forced_negative_fast hs hno [] [3,5,13,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2211
    have neg2320 := forced_negative_fast hs hno [] [3,7,11,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2320
    have neg2623 := forced_negative_fast hs hno [] [4,6,10,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2623
    have neg2670 := forced_negative_fast hs hno [] [4,7,9,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2670
    let upper : Int :=
      (76:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + (w 18 + 0))))))))))))))))))) +
      (19:Int)*(w 8-w 9) +
      (19:Int)*(w 12-w 13) +
      (19:Int)*(w 13-w 14)
    let lower : Int :=
      (76:Int)*(w 0+w 8+w 12+w 16) +
      (57:Int)*(w 1+w 6+w 13+w 17) +
      (19:Int)*(w 1+w 8+w 11+w 17) +
      (57:Int)*(w 2+w 5+w 10+w 18) +
      (19:Int)*(w 2+w 9+w 12+w 14) +
      (19:Int)*(w 3+w 4+w 11+w 18) +
      (19:Int)*(w 3+w 5+w 13+w 15) +
      (38:Int)*(w 3+w 7+w 11+w 14) +
      (19:Int)*(w 4+w 6+w 10+w 15) +
      (38:Int)*(w 4+w 7+w 9+w 15)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n678 : (w 0+w 8+w 12+w 16)<0 := by omega
    have n1264 : (w 1+w 6+w 13+w 17)<0 := by omega
    have n1353 : (w 1+w 8+w 11+w 17)<0 := by omega
    have n1741 : (w 2+w 5+w 10+w 18)<0 := by omega
    have n1952 : (w 2+w 9+w 12+w 14)<0 := by omega
    have n2125 : (w 3+w 4+w 11+w 18)<0 := by omega
    have n2211 : (w 3+w 5+w 13+w 15)<0 := by omega
    have n2320 : (w 3+w 7+w 11+w 14)<0 := by omega
    have n2623 : (w 4+w 6+w 10+w 15)<0 := by omega
    have n2670 : (w 4+w 7+w 9+w 15)<0 := by omega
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
