import MMSConjecture.Deletion

namespace MMSConjecture

private def splits (d : Nat) (xs : List Int) : List (List Int × List Int) :=
  match d,xs with
  | 0,l => [([],l)]
  | _+1,[] => []
  | j+1,w::l => ((splits j l).map (fun (b,r) => (w::b,r))) ++
                  ((splits (j+1) l).map (fun (b,r) => (b,w::r)))

private theorem split_left (d : Nat) (xs : List Int) :
    (splits d xs).map Prod.fst = sublistsOfLen d xs := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons w xs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [splits,sublistsOfLen,← ih d,← ih (d+1)]
      simp [List.map_map,Function.comp_def]

private theorem split_info {z : List Int × List Int} {l : List Int} {d : Nat} (hz : z ∈ splits d l) :
    z.1.length = d ∧ z.1.length + z.2.length = l.length ∧ z.1.sum+z.2.sum = l.sum := by
  induction l generalizing d z with
  | nil => cases d <;> simp_all [splits]
  | cons w l ih =>
    cases d with
    | zero => simp [splits] at hz; subst z; simp
    | succ d =>
      simp only [splits,List.mem_append,List.mem_map] at hz
      rcases hz with ⟨⟨b,r⟩,h,rfl⟩ | ⟨⟨b,r⟩,h,rfl⟩ <;>
        have hh := ih h <;> simp at hh ⊢ <;> omega

private theorem sum_add (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a+g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem count_nil_of_lt (l : List Int) (k : Nat) (h : l.length < k) (t : Int) :
    countAt k l t = 0 := by
  have := List.length_filter_le (fun s : List Int => decide (0 ≤ t+s.sum)) (sublistsOfLen k l)
  rw [sublistsOfLen_length,binom_gt _ _ h] at this
  exact Nat.eq_zero_of_le_zero this

private def pairSum (d k : Nat) (l : List Int) (t : Int) :=
  ((splits d l).map (fun z => countAt k z.2 t)).sum

private theorem pair_formula (d k : Nat) (l : List Int) (t : Int) :
    pairSum d k l t = binom (l.length-k) d * countAt k l t := by
  induction l generalizing d k t with
  | nil => cases d <;> cases k <;> simp [pairSum,splits,binom,countAt,sublistsOfLen]
  | cons w l ih =>
    cases d with
    | zero => simp [pairSum,splits,binom]
    | succ d =>
      cases k with
      | zero =>
        have he (r : List Int) : countAt 0 (w::r) t = countAt 0 r t := by simp [countAt,sublistsOfLen]
        change pairSum (d+1) (0+0) (w::l) t = _
        simp only [pairSum,splits,List.map_append,List.map_map,Function.comp_def,List.sum_append,he]
        change pairSum d 0 l t + pairSum (d+1) 0 l t = _
        simp [ih,binom,Nat.add_mul]
      | succ k =>
        have step : pairSum (d+1) (k+1) (w::l) t =
            pairSum d (k+1) l t + (pairSum (d+1) k l (t+w) + pairSum (d+1) (k+1) l t) := by
          simp [pairSum,splits,List.map_map,Function.comp_def,count_step,sum_add]
        rw [step,ih,ih,ih,count_step,List.length_cons,Nat.succ_sub_succ_eq_sub]
        by_cases hl : k < l.length
        · rw [show l.length-k = (l.length-(k+1))+1 by omega,binom]
          grind
        · rw [count_nil_of_lt l (k+1) (by omega)]
          simp

private theorem star_ratio (n k : Nat) (hk : 0 < k) (hn : k ≤ n) :
    k*binom n k = n*binom (n-1) (k-1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have h := binom_ratio n k
      rw [binom,Nat.mul_add,h]
      simp only [Nat.succ_sub_one]
      rw [← Nat.add_mul]; congr 1; omega

private theorem sum_filter_lower (l : List α) (f : α → Nat) (p : α → Bool) (d : Nat)
    (h : ∀ a ∈ l, p a = true → d ≤ f a) :
    (l.filter p).length * d ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    cases he : p a with
    | false => simp [he]; omega
    | true => have hh := h a (by simp) he; simp [he,Nat.succ_mul]; omega

/-- The Manickam–Miklós extension step. A proof for (m,k) also proves (m+k,k). -/
theorem mms_add_k {m k : Nat} (hk : 0 < k) (hkm : k ≤ m) (h : MMSHolds m k) :
    MMSHolds (m+k) k := by
  apply mms_list_iff.mpr
  intro l hl hs
  let T := binom (m-1) (k-1)
  let G := countAt k l 0
  let B := binom (m+k) k
  let bad := fun (z : List Int × List Int) => decide (z.1.sum < 0)
  have hlow := sum_filter_lower (splits k l) (fun z => countAt k z.2 0) bad T (by
    intro z hz hb
    obtain ⟨hb',hr,ht⟩ := split_info hz
    have hneg : z.1.sum < 0 := of_decide_eq_true hb
    exact mms_list_iff.mp h _ (by omega) (by omega))
  change ((splits k l).filter bad).length*T ≤ pairSum k k l 0 at hlow
  rw [pair_formula,hl,Nat.add_sub_cancel] at hlow
  have count : ((splits k l).filter bad).length + G = B := by
    have left := split_left k l
    have ha : ((splits k l).filter bad).length =
        ((sublistsOfLen k l).filter (fun a => decide (a.sum < 0))).length := by
      rw [← left,List.filter_map,List.length_map]; rfl
    rw [ha]
    change _ + ((sublistsOfLen k l).filter (fun a => decide (0 ≤ 0+a.sum))).length = _
    have hp := List.filter_append_perm (fun a : List Int => decide (a.sum < 0)) (sublistsOfLen k l)
    have he (a : List Int) : (!decide (a.sum < 0)) = decide (0 ≤ a.sum) := by
      by_cases h : a.sum < 0 <;> simp [h,show (0 ≤ a.sum) ↔ ¬ a.sum < 0 by omega]
    simpa [B,hl,sublistsOfLen_length,he] using hp.length_eq
  have hscaled := Nat.mul_le_mul_left k hlow
  have hr := star_ratio m k hk hkm
  have hpos : 0 < T := by
    dsimp [T]
    have hbpos (u v : Nat) (hv : v ≤ u) : 0 < binom u v := by
      induction u generalizing v with
      | zero => obtain rfl : v=0 := Nat.eq_zero_of_le_zero hv; decide
      | succ u ih => cases v with
        | zero => simp [binom]
        | succ v => have h' := ih v (by omega); simp [binom]; omega
    exact hbpos _ _ (by omega)
  have hh : k*((splits k l).filter bad).length ≤ m*G := by
    apply Nat.le_of_mul_le_mul_right (c:=T) _ hpos
    calc
      _ = k*(((splits k l).filter bad).length*T) := by ac_rfl
      _ ≤ _ := hscaled
      _ = k*binom m k * G := by dsimp [G]; ac_rfl
      _ = _ := by rw [hr]; dsimp [T]; ac_rfl
  have hfin : k*B ≤ (m+k)*G := by rw [← count,Nat.mul_add,Nat.add_mul]; omega
  rw [show k*B = (m+k)*binom (m+k-1) (k-1) from star_ratio _ _ hk (by omega)] at hfin
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- Only the k−1 nonmultiples strictly between 4k and 5k are needed for a fixed k. -/
theorem mms_window_iff (k : Nat) (hk : 0 < k) :
    (∀ n : Nat, 4*k ≤ n → MMSHolds n k) ↔
    (∀ n : Nat, 4*k < n → n < 5*k → MMSHolds n k) := by
  constructor
  · intro h n hl _; exact h n (by omega)
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : n = 4*k
      · subst n; exact mms_four_mul _ hk
      by_cases hl : n < 5*k
      · exact h n (by omega) hl
      · have hprev := ih (n-k) (by omega) (by omega)
        simpa only [show n-k+k=n by omega] using mms_add_k hk (by omega : k ≤ n-k) hprev

theorem mms_k8_iff : MMS_k8 ↔ ∀ n : Nat, 33 ≤ n → n ≤ 39 → MMSHolds n 8 := by
  rw [MMS_k8,mms_window_iff 8 (by decide)]
  constructor <;> intro h n hl hu <;> exact h n (by omega) (by omega)

theorem mms_k9_iff : MMS_k9 ↔ ∀ n : Nat, 37 ≤ n → n ≤ 44 → MMSHolds n 9 := by
  rw [MMS_k9,mms_window_iff 9 (by decide)]
  constructor <;> intro h n hl hu <;> exact h n (by omega) (by omega)

theorem mms_k10_iff : MMS_k10 ↔ ∀ n : Nat, 41 ≤ n → n ≤ 49 → MMSHolds n 10 := by
  rw [MMS_k10,mms_window_iff 10 (by decide)]
  constructor <;> intro h n hl hu <;> exact h n (by omega) (by omega)

theorem mms_scale {n k d : Nat} (hd : 0<d) (hk : 0<k) (hkn : k≤n) (base : MMSHolds n k) :
    MMSHolds (d*n) (d*k) :=
  grouped_mms hd hk hkn (binom_pos _ _ (by omega)) (star_ratio _ _ hk hkn) base

end MMSConjecture
