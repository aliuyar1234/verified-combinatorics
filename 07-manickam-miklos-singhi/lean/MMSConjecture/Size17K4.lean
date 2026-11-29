import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_17_4 : MMSHolds 17 4 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + 0))))))))))))))))) at hsum
  by_cases h318 : 0 ≤ (w 0+w 4+w 9+w 16)
  ·
    by_cases h464 : 0 ≤ (w 0+w 7+w 11+w 15)
    ·
      by_cases h549 : 0 ≤ (w 0+w 11+w 15+w 16)
      ·
        have known0 : ∀ t ∈ ([] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
          simp
        have neg559 := forced_negative_fast hs hno [] [0,14,15,16] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg559
        have known1 : ∀ t ∈ ([[0,11,15,16]] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          subst t
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg653 := forced_negative_fast hs hno [[0,11,15,16]] [1,3,4,7] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg653
        have neg1027 := forced_negative_fast hs hno [[0,11,15,16]] [2,3,5,6] known1 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1027
        let upper : Int :=
          (68:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + 0))))))))))))))))) +
          (85:Int)*(w 2-w 3) +
          (238:Int)*(w 3-w 4) +
          (238:Int)*(w 4-w 5) +
          (323:Int)*(w 5-w 6) +
          (408:Int)*(w 6-w 7) +
          (408:Int)*(w 7-w 8) +
          (340:Int)*(w 8-w 9) +
          (272:Int)*(w 9-w 10) +
          (204:Int)*(w 10-w 11) +
          (136:Int)*(w 11-w 12) +
          (68:Int)*(w 12-w 13)
        let lower : Int :=
          (68:Int)*(w 0+w 14+w 15+w 16) +
          (68:Int)*(w 1+w 3+w 4+w 7) +
          (153:Int)*(w 2+w 3+w 5+w 6)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n559 : (w 0+w 14+w 15+w 16)<0 := by omega
        have n653 : (w 1+w 3+w 4+w 7)<0 := by omega
        have n1027 : (w 2+w 3+w 5+w 6)<0 := by omega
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
        have neg549 : (w 0+w 11+w 15+w 16) < 0 := Int.lt_of_not_ge h549
        have known0 : ∀ t ∈ ([[0,4,9,16],[0,7,11,15]] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
          intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl
          all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
        have neg832 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [1,5,10,14] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg832
        have neg871 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [1,6,9,14] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg871
        have neg912 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [1,7,10,13] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg912
        have neg1175 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [2,5,7,14] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1175
        have neg1188 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [2,5,9,12] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1188
        have neg1226 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [2,6,8,12] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1226
        have neg1413 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [3,4,8,13] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1413
        have neg1419 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [3,4,9,12] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1419
        have neg1511 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [3,6,8,11] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1511
        have neg1737 := forced_negative_fast hs hno [[0,4,9,16],[0,7,11,15]] [4,6,9,10] known0 (by simp) (by decide)
        simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1737
        let upper : Int :=
          (68:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + 0))))))))))))))))) +
          (17:Int)*(w 11-w 12)
        let lower : Int :=
          (68:Int)*(w 0+w 11+w 15+w 16) +
          (17:Int)*(w 1+w 5+w 10+w 14) +
          (17:Int)*(w 1+w 6+w 9+w 14) +
          (34:Int)*(w 1+w 7+w 10+w 13) +
          (34:Int)*(w 2+w 5+w 7+w 14) +
          (17:Int)*(w 2+w 5+w 9+w 12) +
          (17:Int)*(w 2+w 6+w 8+w 12) +
          (34:Int)*(w 3+w 4+w 8+w 13) +
          (17:Int)*(w 3+w 4+w 9+w 12) +
          (17:Int)*(w 3+w 6+w 8+w 11) +
          (17:Int)*(w 4+w 6+w 9+w 10)
        have hpos : 0 ≤ upper := by
          dsimp only [upper]
          repeat' first
            | exact Int.mul_nonneg (by decide) hsum
            | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
            | apply Int.add_nonneg
            | decide
        have n549 : (w 0+w 11+w 15+w 16)<0 := by omega
        have n832 : (w 1+w 5+w 10+w 14)<0 := by omega
        have n871 : (w 1+w 6+w 9+w 14)<0 := by omega
        have n912 : (w 1+w 7+w 10+w 13)<0 := by omega
        have n1175 : (w 2+w 5+w 7+w 14)<0 := by omega
        have n1188 : (w 2+w 5+w 9+w 12)<0 := by omega
        have n1226 : (w 2+w 6+w 8+w 12)<0 := by omega
        have n1413 : (w 3+w 4+w 8+w 13)<0 := by omega
        have n1419 : (w 3+w 4+w 9+w 12)<0 := by omega
        have n1511 : (w 3+w 6+w 8+w 11)<0 := by omega
        have n1737 : (w 4+w 6+w 9+w 10)<0 := by omega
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
      have neg464 : (w 0+w 7+w 11+w 15) < 0 := Int.lt_of_not_ge h464
      have known0 : ∀ t ∈ ([[0,4,9,16]] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg886 := forced_negative_fast hs hno [[0,4,9,16]] [1,6,12,14] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg886
      have known1 : ∀ t ∈ ([] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
        simp
      have neg909 := forced_negative_fast hs hno [] [1,7,9,16] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg909
      have neg1143 := forced_negative_fast hs hno [] [2,4,10,16] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1143
      have neg1275 := forced_negative_fast hs hno [[0,4,9,16]] [2,7,10,12] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1275
      have neg1469 := forced_negative_fast hs hno [[0,4,9,16]] [3,5,8,14] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1469
      have neg1475 := forced_negative_fast hs hno [[0,4,9,16]] [3,5,9,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1475
      have neg1513 := forced_negative_fast hs hno [[0,4,9,16]] [3,6,8,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1513
      let upper : Int :=
        (68:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + 0))))))))))))))))) +
        (17:Int)*(w 3-w 4) +
        (34:Int)*(w 7-w 8)
      let lower : Int :=
        (68:Int)*(w 0+w 7+w 11+w 15) +
        (51:Int)*(w 1+w 6+w 12+w 14) +
        (17:Int)*(w 1+w 7+w 9+w 16) +
        (51:Int)*(w 2+w 4+w 10+w 16) +
        (17:Int)*(w 2+w 7+w 10+w 12) +
        (17:Int)*(w 3+w 5+w 8+w 14) +
        (51:Int)*(w 3+w 5+w 9+w 13) +
        (17:Int)*(w 3+w 6+w 8+w 13)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n464 : (w 0+w 7+w 11+w 15)<0 := by omega
      have n886 : (w 1+w 6+w 12+w 14)<0 := by omega
      have n909 : (w 1+w 7+w 9+w 16)<0 := by omega
      have n1143 : (w 2+w 4+w 10+w 16)<0 := by omega
      have n1275 : (w 2+w 7+w 10+w 12)<0 := by omega
      have n1469 : (w 3+w 5+w 8+w 14)<0 := by omega
      have n1475 : (w 3+w 5+w 9+w 13)<0 := by omega
      have n1513 : (w 3+w 6+w 8+w 13)<0 := by omega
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
    have neg318 : (w 0+w 4+w 9+w 16) < 0 := Int.lt_of_not_ge h318
    have known0 : ∀ t ∈ ([] : List (List (Fin 17))), 0 ≤ subsetSum w t := by
      simp
    have neg883 := forced_negative_fast hs hno [] [1,6,11,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg883
    have neg914 := forced_negative_fast hs hno [] [1,7,10,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg914
    have neg1201 := forced_negative_fast hs hno [] [2,5,11,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1201
    have neg1249 := forced_negative_fast hs hno [] [2,6,12,13] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1249
    have neg1281 := forced_negative_fast hs hno [] [2,7,11,13] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1281
    have neg1482 := forced_negative_fast hs hno [] [3,5,10,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1482
    have neg1490 := forced_negative_fast hs hno [] [3,5,12,13] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1490
    have neg1550 := forced_negative_fast hs hno [] [3,7,8,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1550
    have neg1915 := forced_negative_fast hs hno [] [5,6,11,12] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1915
    let upper : Int :=
      (68:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + 0))))))))))))))))) +
      (34:Int)*(w 7-w 8)
    let lower : Int :=
      (68:Int)*(w 0+w 4+w 9+w 16) +
      (17:Int)*(w 1+w 6+w 11+w 15) +
      (51:Int)*(w 1+w 7+w 10+w 15) +
      (17:Int)*(w 2+w 5+w 11+w 14) +
      (34:Int)*(w 2+w 6+w 12+w 13) +
      (17:Int)*(w 2+w 7+w 11+w 13) +
      (17:Int)*(w 3+w 5+w 10+w 14) +
      (17:Int)*(w 3+w 5+w 12+w 13) +
      (34:Int)*(w 3+w 7+w 8+w 14) +
      (17:Int)*(w 5+w 6+w 11+w 12)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n318 : (w 0+w 4+w 9+w 16)<0 := by omega
    have n883 : (w 1+w 6+w 11+w 15)<0 := by omega
    have n914 : (w 1+w 7+w 10+w 15)<0 := by omega
    have n1201 : (w 2+w 5+w 11+w 14)<0 := by omega
    have n1249 : (w 2+w 6+w 12+w 13)<0 := by omega
    have n1281 : (w 2+w 7+w 11+w 13)<0 := by omega
    have n1482 : (w 3+w 5+w 10+w 14)<0 := by omega
    have n1490 : (w 3+w 5+w 12+w 13)<0 := by omega
    have n1550 : (w 3+w 7+w 8+w 14)<0 := by omega
    have n1915 : (w 5+w 6+w 11+w 12)<0 := by omega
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
