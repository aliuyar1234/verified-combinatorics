import MMSConjecture.Triples

namespace MMSConjecture

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem size_18_4 : MMSHolds 18 4 := by
  apply sorted_indices
  intro w hs hsum
  apply Classical.byContradiction; intro hno
  change 0 ≤ (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + 0)))))))))))))))))) at hsum
  by_cases h448 : 0 ≤ (w 0+w 5+w 12+w 16)
  ·
    by_cases h592 : 0 ≤ (w 0+w 8+w 14+w 17)
    ·
      have known0 : ∀ t ∈ ([] : List (List (Fin 18))), 0 ≤ subsetSum w t := by
        simp
      have neg679 := forced_negative_fast hs hno [] [0,15,16,17] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg679
      have known1 : ∀ t ∈ ([[0,8,14,17]] : List (List (Fin 18))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg1085 := forced_negative_fast hs hno [[0,8,14,17]] [1,7,9,11] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1085
      have neg1349 := forced_negative_fast hs hno [[0,8,14,17]] [2,4,6,13] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1349
      have neg1431 := forced_negative_fast hs hno [[0,8,14,17]] [2,5,8,10] known1 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1431
      let upper : Int :=
        (36:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + 0)))))))))))))))))) +
        (54:Int)*(w 2-w 3) +
        (18:Int)*(w 3-w 4) +
        (54:Int)*(w 4-w 5) +
        (36:Int)*(w 5-w 6) +
        (72:Int)*(w 6-w 7) +
        (72:Int)*(w 7-w 8) +
        (54:Int)*(w 8-w 9) +
        (54:Int)*(w 9-w 10) +
        (36:Int)*(w 10-w 11) +
        (36:Int)*(w 11-w 12) +
        (36:Int)*(w 13-w 14)
      let lower : Int :=
        (36:Int)*(w 0+w 15+w 16+w 17) +
        (36:Int)*(w 1+w 7+w 9+w 11) +
        (72:Int)*(w 2+w 4+w 6+w 13) +
        (18:Int)*(w 2+w 5+w 8+w 10)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n679 : (w 0+w 15+w 16+w 17)<0 := by omega
      have n1085 : (w 1+w 7+w 9+w 11)<0 := by omega
      have n1349 : (w 2+w 4+w 6+w 13)<0 := by omega
      have n1431 : (w 2+w 5+w 8+w 10)<0 := by omega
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
      have neg592 : (w 0+w 8+w 14+w 17) < 0 := Int.lt_of_not_ge h592
      have known0 : ∀ t ∈ ([[0,5,12,16]] : List (List (Fin 18))), 0 ≤ subsetSum w t := by
        intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega
      have neg1058 := forced_negative_fast hs hno [[0,5,12,16]] [1,6,11,16] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1058
      have neg1102 := forced_negative_fast hs hno [[0,5,12,16]] [1,7,11,15] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1102
      have neg1451 := forced_negative_fast hs hno [[0,5,12,16]] [2,5,10,15] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1451
      have neg1549 := forced_negative_fast hs hno [[0,5,12,16]] [2,7,10,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1549
      have neg1743 := forced_negative_fast hs hno [[0,5,12,16]] [3,4,9,16] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1743
      have neg1819 := forced_negative_fast hs hno [[0,5,12,16]] [3,5,11,13] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1819
      have neg2146 := forced_negative_fast hs hno [[0,5,12,16]] [4,6,9,12] known0 (by simp) (by decide)
      simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2146
      let upper : Int :=
        (36:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + 0)))))))))))))))))) +
        (18:Int)*(w 11-w 12)
      let lower : Int :=
        (36:Int)*(w 0+w 8+w 14+w 17) +
        (18:Int)*(w 1+w 6+w 11+w 16) +
        (18:Int)*(w 1+w 7+w 11+w 15) +
        (18:Int)*(w 2+w 5+w 10+w 15) +
        (18:Int)*(w 2+w 7+w 10+w 13) +
        (18:Int)*(w 3+w 4+w 9+w 16) +
        (18:Int)*(w 3+w 5+w 11+w 13) +
        (18:Int)*(w 4+w 6+w 9+w 12)
      have hpos : 0 ≤ upper := by
        dsimp only [upper]
        repeat' first
          | exact Int.mul_nonneg (by decide) hsum
          | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
          | apply Int.add_nonneg
          | decide
      have n592 : (w 0+w 8+w 14+w 17)<0 := by omega
      have n1058 : (w 1+w 6+w 11+w 16)<0 := by omega
      have n1102 : (w 1+w 7+w 11+w 15)<0 := by omega
      have n1451 : (w 2+w 5+w 10+w 15)<0 := by omega
      have n1549 : (w 2+w 7+w 10+w 13)<0 := by omega
      have n1743 : (w 3+w 4+w 9+w 16)<0 := by omega
      have n1819 : (w 3+w 5+w 11+w 13)<0 := by omega
      have n2146 : (w 4+w 6+w 9+w 12)<0 := by omega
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
    have neg448 : (w 0+w 5+w 12+w 16) < 0 := Int.lt_of_not_ge h448
    have known0 : ∀ t ∈ ([] : List (List (Fin 18))), 0 ≤ subsetSum w t := by
      simp
    have neg1098 := forced_negative_fast hs hno [] [1,7,10,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1098
    have neg1111 := forced_negative_fast hs hno [] [1,7,13,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1111
    have neg1393 := forced_negative_fast hs hno [] [2,4,11,17] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1393
    have neg1506 := forced_negative_fast hs hno [] [2,6,10,15] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1506
    have neg1943 := forced_negative_fast hs hno [] [3,8,9,14] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg1943
    have neg2160 := forced_negative_fast hs hno [] [4,6,11,13] known0 (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg2160
    let upper : Int :=
      (36:Int)*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + (w 14 + (w 15 + (w 16 + (w 17 + 0))))))))))))))))))
    let lower : Int :=
      (36:Int)*(w 0+w 5+w 12+w 16) +
      (18:Int)*(w 1+w 7+w 10+w 17) +
      (18:Int)*(w 1+w 7+w 13+w 15) +
      (18:Int)*(w 2+w 4+w 11+w 17) +
      (18:Int)*(w 2+w 6+w 10+w 15) +
      (36:Int)*(w 3+w 8+w 9+w 14) +
      (18:Int)*(w 4+w 6+w 11+w 13)
    have hpos : 0 ≤ upper := by
      dsimp only [upper]
      repeat' first
        | exact Int.mul_nonneg (by decide) hsum
        | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))
        | apply Int.add_nonneg
        | decide
    have n448 : (w 0+w 5+w 12+w 16)<0 := by omega
    have n1098 : (w 1+w 7+w 10+w 17)<0 := by omega
    have n1111 : (w 1+w 7+w 13+w 15)<0 := by omega
    have n1393 : (w 2+w 4+w 11+w 17)<0 := by omega
    have n1506 : (w 2+w 6+w 10+w 15)<0 := by omega
    have n1943 : (w 3+w 8+w 9+w 14)<0 := by omega
    have n2160 : (w 4+w 6+w 11+w 13)<0 := by omega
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
