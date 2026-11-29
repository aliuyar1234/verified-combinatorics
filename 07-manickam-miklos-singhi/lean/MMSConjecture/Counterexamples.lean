import MMSConjecture.Order

namespace MMSConjecture

theorem countAt_replicate (m k : Nat) (v t : Int) :
    countAt k (List.replicate m v) t = if 0 ≤ t + (k:Int)*v then binom m k else 0 := by
  induction m generalizing k t with
  | zero => cases k with
    | zero => by_cases ht : 0 ≤ t <;> simp [countAt,sublistsOfLen,binom,ht]
    | succ k => simp [countAt,sublistsOfLen,binom]
  | succ m ih =>
    cases k with
    | zero => by_cases ht : 0 ≤ t <;> simp [countAt,sublistsOfLen,binom,ht]
    | succ k =>
      rw [List.replicate_succ,count_step,ih,ih]
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,binom]
      rw [show t+v+k*v = t+(k*v+v) by omega]
      split <;> simp_all

theorem binom_pos (n k : Nat) (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    decide
  | succ n ih => cases k with
    | zero => simp [binom]
    | succ k => have := ih k (by omega); simp [binom]; omega

theorem binom_ratio (n k : Nat) :
    (k+1)*binom n (k+1) = (n-k)*binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    by_cases hk : n < k
    · have h1 := binom_gt (n+1) (k+1) (by omega : n+1 < k+1)
      have h2 : n+1-k = 0 := by omega
      simp [h1,h2]
    · cases k with
      | zero => have g := ih 0; simp [binom] at g ⊢; omega
      | succ k =>
        have h := ih (k+1)
        have g := ih k
        have hn : n+1-(k+1) = n-k := by omega
        have hu : n-k = n-(k+1)+1 := by omega
        simp only [binom,hn,Nat.mul_add]
        calc
          _ = (k+1)*binom n (k+1) + (binom n (k+1) + (k+1+1)*binom n (k+1+1)) := by
            rw [Nat.succ_mul]; ac_rfl
          _ = _ := by rw [g,h]; simp only [hu,Nat.succ_mul]; omega

private theorem binom_lt_next (m j : Nat) (h : 2*j+1 < m) : binom m j < binom m (j+1) := by
  have hr := binom_ratio m j
  have hp := binom_pos m j (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right (show j+1 < m-j by omega) hp
  rw [← hr] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Three positive coordinates disprove MMS throughout the open interval (2k,3k). -/
theorem not_mms_between_two_three {n k : Nat} (hk : 3 ≤ k) (hl : 2*k < n) (hu : n < 3*k) :
    ¬ MMSHolds n k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  let tail := List.replicate m (-3 : Int)
  let ws := (m:Int)::m::m::tail
  have hlen : ws.length = m+3 := by simp [ws,tail]
  have hsum : ws.sum = 0 := by simp [ws,tail,List.sum_replicate_int]; omega
  intro h
  have hb := mms_list_iff.mp h ws hlen (by omega)
  have hlt := binom_lt_next m (j+1) (by omega)
  simp only [ws,tail,count_step,countAt_replicate,Int.natCast_succ,Int.add_mul,Int.one_mul,
    Int.zero_add] at hb
  repeat' split at hb <;> try omega
  all_goals simp only [Nat.succ_sub_one,binom] at hb <;> omega

theorem not_mms_three_mul_sub_one (k : Nat) (hk : 3 ≤ k) :
    ¬ MMSHolds (3*k-1) k := not_mms_between_two_three hk (by omega) (by omega)

/-- At n = 3k+1 the three-negative witness misses the target by exactly C(n-3,k-3). -/
theorem three_negative_deficit (j : Nat) :
    binom (3*j+9) (j+2) = binom (3*j+7) (j+3) + binom (3*j+7) j := by
  let m := 3*j+7
  have r₁ := binom_ratio m (j+1)
  have r₂ := binom_ratio m (j+2)
  rw [show m-(j+1) = 2*(j+3) by dsimp [m]; omega] at r₁
  rw [show m-(j+2) = (j+2)+(j+3) by dsimp [m]; omega,Nat.add_mul (j+2) (j+3), r₁] at r₂
  have h : binom m (j+3) = 2*binom m (j+1) + binom m (j+2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < j+3 by omega)
    rw [Nat.mul_add]
    calc
      _ = _ := r₂
      _ = _ := by ac_rfl
  change binom (m+2) (j+2) = _
  rw [show binom (m+2) (j+2) = (binom m j + binom m (j+1)) +
    (binom m (j+1) + binom m (j+2)) by rfl]
  change _ = binom m (j+3) + binom m j
  rw [h]; omega

theorem not_mms_three_mul_add_one (k : Nat) (hk : 3 ≤ k) :
    ¬ MMSHolds (3*k+1) k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  let m := 3*j+7
  let v := -(m : Int)
  let ws := v::v::v::List.replicate m (3 : Int)
  have hlen : ws.length = 3*(j+3)+1 := by simp [m,ws]; omega
  have hsum : ws.sum = 0 := by simp [ws,v,List.sum_replicate_int]; omega
  intro h
  have hb := mms_list_iff.mp h ws hlen (by omega)
  have he := three_negative_deficit j
  have hp := binom_pos (3*j+7) j (by omega)
  rw [show 3*(j+3)+1-1 = 3*j+9 by omega,show j+3-1=j+2 by omega] at hb
  simp only [ws,v,m,count_step,countAt_replicate,Int.natCast_succ,Int.add_mul,Int.one_mul,
    Int.zero_add,Int.natCast_zero,Int.natCast_mul] at hb
  repeat' split at hb <;> try omega
  all_goals rw [show j+2+1 = j+3 by omega] at hb; omega

/-- A universal integer linear threshold must be at least four. -/
theorem linear_bound_ge_four {C : Nat} (h : MMS_LinearBound C) : 4 ≤ C := by
  by_cases hc : 4 ≤ C
  · exact hc
  · exact False.elim (not_mms_three_mul_add_one 3 (by decide) (h 3 10 (by decide) (by omega)))

end MMSConjecture
