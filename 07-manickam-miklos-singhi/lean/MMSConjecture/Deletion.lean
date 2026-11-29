import MMSConjecture.Counterexamples
import MMSConjecture.Pairs

namespace MMSConjecture

theorem bad_split (k : Nat) (l : List Int) (t : Int)
    (h : countAt k l t < binom l.length k) :
    ∃ b r : List Int, l.Perm (b++r) ∧ b.length = k ∧ t+b.sum < 0 := by
  induction l generalizing k t with
  | nil =>
    cases k with
    | zero =>
      refine ⟨[],[],.refl _,rfl,?_⟩
      by_cases ht : 0 ≤ t <;> simp_all [countAt,sublistsOfLen,binom]
    | succ k => simp [binom] at h
  | cons w l ih =>
    cases k with
    | zero =>
      refine ⟨[],w::l,.refl _,rfl,?_⟩
      by_cases ht : 0 ≤ t <;> simp_all [countAt,sublistsOfLen,binom]
    | succ k =>
      rw [count_step,List.length_cons,binom] at h
      by_cases hc : countAt k l (t+w) < binom l.length k
      · obtain ⟨b,r,hp,hb,ht⟩ := ih k _ hc
        exact ⟨w::b,r,hp.cons _,by simp [hb],by simp; omega⟩
      · obtain ⟨b,r,hp,hb,ht⟩ := ih (k+1) t (by omega)
        exact ⟨b,w::r,(hp.cons _).trans List.perm_middle.symm,hb,ht⟩

theorem count_le_prepend (k : Nat) (b r : List Int) (t : Int) :
    countAt k r t ≤ countAt k (b++r) t := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons a b ih =>
    cases k with
    | zero => simp [countAt,sublistsOfLen]
    | succ j => rw [List.cons_append,count_step]; omega

theorem trim (l : List Int) (hs : 0 ≤ l.sum) (m : Nat) (hm : m ≤ l.length) :
    ∃ b r : List Int, l.Perm (b++r) ∧ r.length = m ∧ 0 ≤ r.sum := by
  by_cases he : m = l.length
  · exact ⟨[],l,.refl _,he.symm,hs⟩
  · obtain ⟨a,t,hp,ht⟩ := removable l (by intro h; simp [h] at hm he; omega) hs
    have hlen := hp.length_eq
    obtain ⟨b,r,hq,hr,hgood⟩ := trim t ht m (by simp at hlen; omega)
    exact ⟨a::b,r,hp.trans (hq.cons _),hr,hgood⟩
termination_by l.length
decreasing_by simp at hlen; omega

theorem binom_mono {a b : Nat} (h : a ≤ b) (j : Nat) : binom a j ≤ binom b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => cases j with
    | zero => simp [binom]
    | succ j => rw [binom]; omega

theorem binom_loss (a b j : Nat) (h : a ≤ b) :
    binom b (j+1) ≤ binom a (j+1) + (b-a)*binom (b-1) j := by
  induction b with
  | zero => simp [binom]
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; simp
    · have hab : a ≤ b := by omega
      have hh := ih hab
      rw [binom,show b+1-a = (b-a)+1 by omega,Nat.succ_mul,Nat.add_one_sub_one]
      have hm := Nat.mul_le_mul_left (b-a) (binom_mono (show b-1 ≤ b by omega) j)
      omega

def score (k : Nat) (l : List Int) (t : Int) : Int :=
  ((sublistsOfLen k l).map (fun s => t+s.sum)).sum

def frequency : Nat → Nat → Nat
  | n+1,k+1 => binom n k
  | _,_ => 0

theorem score_eq (k : Nat) (l : List Int) (t : Int) :
    score k l t = (binom l.length k : Int)*t + (frequency l.length k : Int)*l.sum := by
  induction l generalizing k t with
  | nil => cases k <;> simp [score,binom,sublistsOfLen,frequency]
  | cons a l ih =>
    cases k with
    | zero => simp [score,sublistsOfLen,binom,frequency]
    | succ k =>
      have hstep : score (k+1) (a::l) t = score k l (t+a) + score (k+1) l t := by
        simp [score,sublistsOfLen,List.map_map,Function.comp_def,Int.add_assoc]
      rw [hstep,ih,ih]
      cases l with
      | nil => cases k <;> simp [binom,frequency]
      | cons b r =>
        cases k with
        | zero => simp [binom,frequency,Int.add_mul]; grind
        | succ j => simp [binom,frequency,Int.add_mul]; grind

private theorem score_le (k : Nat) (l : List Int) (a : Int)
    (hmax : ∀ v ∈ l, v ≤ a) :
    score k l a ≤ (countAt k l a : Int) * (((k: Int)+1)*a) := by
  have hsub (s : List Int) (hs : s ∈ sublistsOfLen k l) :
      s.length = k ∧ ∀ v ∈ s, v ≤ a := by
    induction l generalizing k s with
    | nil =>
      cases k <;> simp_all [sublistsOfLen]
    | cons w l ih =>
      cases k with
      | zero => simp_all [sublistsOfLen]
      | succ k =>
        simp only [sublistsOfLen,List.mem_append,List.mem_map] at hs
        have ht : ∀ v ∈ l, v ≤ a := fun v hv => hmax v (by simp [hv])
        rcases hs with ⟨s,hs,rfl⟩ | hs
        · have h := ih k ht s hs
          refine ⟨by simp [h.1],?_⟩
          intro v hv; rcases List.mem_cons.mp hv with rfl | hv
          · exact hmax _ (by simp)
          · exact h.2 v hv
        · exact ih (k+1) ht s hs
  have hsum (s : List Int) (h : ∀ v ∈ s, v ≤ a) : s.sum ≤ (s.length:Int)*a := by
    induction s with
    | nil => simp
    | cons v s ih =>
      have ht := ih (fun w hw => h w (by simp [hw]))
      have hv := h v (by simp)
      simp [Int.add_mul]; omega
  have hbound (s : List Int) (hs : s ∈ sublistsOfLen k l) : a+s.sum ≤ ((k:Int)+1)*a := by
    obtain ⟨hl,hm⟩ := hsub s hs
    have hh := hsum s hm
    rw [hl] at hh
    rw [Int.add_mul]; omega
  unfold score countAt
  generalize sublistsOfLen k l = sets at hbound ⊢
  induction sets with
  | nil => simp
  | cons s sets ih =>
    have hs := hbound s (by simp)
    have ht := ih (fun v hv => hbound v (by simp [hv]))
    by_cases h : 0 ≤ a+s.sum <;> simp [h,Int.add_mul] at hs ht ⊢ <;> omega

private theorem maximum_star (j q : Nat) (a : Int) (l : List Int) (hlen : l.length = q+1)
    (ha : 0 < a) (hs : 0 ≤ a+l.sum) (hm : ∀ v ∈ l, v ≤ a) :
    binom q (j+1) ≤ (j+2)*countAt (j+1) l a := by
  have h := score_le (j+1) l a hm
  rw [score_eq,hlen,binom] at h
  change ↑(binom q j + binom q (j+1)) * a + ↑(binom q j)*l.sum ≤ _ at h
  have hp := Int.mul_nonneg (show 0 ≤ (binom q j : Int) by omega) hs
  have hc : (binom q (j+1) : Int)*a ≤ ((j+2)*countAt (j+1) l a : Nat)*a := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_succ] at h ⊢
    grind
  have := Int.le_of_mul_le_mul_right hc ha
  omega

/-- Delete a negative k-set through the largest weight and trim the remainder to m
    vertices. The first moment on the largest vertex pays for the lost binomial terms. -/
theorem mms_of_binomial_remainder {n k m : Nat} (hk : 2 ≤ k) (hm : 0 < m)
    (hd : k ∣ m) (hlen : m+k ≤ n)
    (hcost : k*(binom (n-1) (k-1)-binom (m-1) (k-1)) ≤ binom (n-2) (k-1)) : MMSHolds n k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, n = q+2 := ⟨n-2,by omega⟩
  apply mms_of_sorted
  intro ws hl hsort hsum
  cases ws with
  | nil => simp at hl
  | cons a l =>
    have hlen' : l.length = q+1 := by simp at hl; omega
    have hmax := (List.pairwise_cons.mp hsort).1
    change 0 ≤ a+l.sum at hsum
    change binom (q+1) (j+1) ≤ countAt (j+2) (a::l) 0
    rw [count_step,Int.zero_add]
    by_cases hx : binom (q+1) (j+1) ≤ countAt (j+1) l a
    · omega
    obtain ⟨b,r,hp,hb,hbad⟩ := bad_split (j+1) l a (by rw [hlen']; omega)
    have hsr := int_sum_perm hp
    rw [List.sum_append] at hsr
    have hr : 0 ≤ r.sum := by omega
    have ha : 0 < a := by
      by_cases ha : 0 < a
      · exact ha
      · have hneg : ∀ v ∈ r, v ≤ 0 := by
          intro v hv
          have hv' := hmax v (hp.mem_iff.mpr (List.mem_append_right _ hv))
          omega
        have hnr : r.sum ≤ 0 := by
          clear hr hsr hp
          induction r with
          | nil => decide
          | cons v r ih =>
            have hv := hneg v (by simp)
            have hh := ih (fun x hx => hneg x (by simp [hx]))
            simp; omega
        omega
    have hstar := maximum_star j q a l hlen' ha hsum hmax
    have hrl := hp.length_eq
    simp [hlen',hb] at hrl
    obtain ⟨c,t,hpt,ht,hnn⟩ := trim r hr m (by omega)
    have hrest := mms_list_iff.mp (mms_of_dvd hm (by omega) hd) t ht hnn
    change binom (m-1) (j+1) ≤ countAt (j+2) t 0 at hrest
    have hcount : countAt (j+2) t 0 ≤ countAt (j+2) l 0 := by
      rw [countAt_perm hp]
      apply Nat.le_trans _ (count_le_prepend _ _ _ _)
      rw [countAt_perm hpt]
      exact count_le_prepend _ _ _ _
    change (j+2)*(binom (q+1) (j+1)-binom (m-1) (j+1)) ≤ binom q (j+1) at hcost
    have hh := Nat.le_of_mul_le_mul_left (Nat.le_trans hcost hstar) (show 0 < j+2 by omega)
    change binom (q+1) (j+1) ≤ countAt (j+1) l a + countAt (j+2) l 0
    omega

theorem mms_of_divisible_remainder {n k m : Nat} (hk : 2 ≤ k) (hm : 0 < m)
    (hd : k ∣ m) (hlen : m+k ≤ n)
    (hcost : k*(k-1)*(n-m) ≤ n-k) : MMSHolds n k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, n = q+2 := ⟨n-2,by omega⟩
  apply mms_of_binomial_remainder hk hm hd hlen
  have hloss := binom_loss (m-1) (q+1) j (by omega)
  rw [show q+1-(m-1) = q+2-m by omega, Nat.add_one_sub_one] at hloss
  have hrat := binom_ratio q j
  have hc : (j+1)*((j+2)*((q+2-m)*binom q j)) ≤ (q-j)*binom q j := by
    have hcost' : (j+2)*(j+1)*(q+2-m) ≤ q-j := by simpa only [show j+2-1 = j+1 by omega,show q+2-(j+2) = q-j by omega] using hcost
    have := Nat.mul_le_mul_right (binom q j) hcost'
    calc
      _ = ((j+2)*(j+1)*(q+2-m))*binom q j := by ac_rfl
      _ ≤ _ := this
  rw [← hrat] at hc
  have hc' := Nat.le_of_mul_le_mul_left hc (Nat.zero_lt_succ _)
  change (j+2)*(binom (q+1) (j+1)-binom (m-1) (j+1)) ≤ binom q (j+1)
  have := Nat.mul_le_mul_left (j+2) (show binom (q+1) (j+1)-binom (m-1) (j+1) ≤ (q+2-m)*binom q j by omega)
  omega

/-- A general upper bound which retains the precise remainder n mod k. -/
theorem mms_remainder_bound {n k : Nat} (hk : 1 ≤ k)
    (hn : k + k*(k-1)*(k+n%k) ≤ n) : MMSHolds n k := by
  by_cases h1 : k = 1
  · subst k; exact mms_one (by omega)
  have h2 : 2 ≤ k := by omega
  have hfac : 1 ≤ k*(k-1) := Nat.mul_pos (by omega) (by omega)
  have hsmall := Nat.mul_le_mul_right (k+n%k) hfac
  rw [Nat.one_mul] at hsmall
  have hd := Nat.mod_add_div n k
  have hp : 0 < n/k := by
    by_cases he : n/k = 0
    · rw [he,Nat.mul_zero,Nat.add_zero] at hd; omega
    · exact Nat.pos_of_ne_zero he
  let m := k*(n/k-1)
  have hm : m + k + n%k = n := by
    have he : (n/k-1).succ = n/k := by omega
    dsimp [m]
    rw [← Nat.mul_succ,he,Nat.add_comm]
    exact hd
  apply mms_of_divisible_remainder h2 (m := m) (by omega) ⟨n/k-1,rfl⟩ (by omega)
  rw [show n-m=k+n%k by omega]
  omega

/-- A residue-independent cubic threshold, weaker than the published quadratic bound. -/
theorem mms_cubic_bound {n k : Nat} (hk : 1 ≤ k)
    (hn : k + k*(k-1)*(2*k-1) ≤ n) : MMSHolds n k := by
  have hr := Nat.mod_lt n (show 0 < k by omega)
  have hh := Nat.mul_le_mul_left (k*(k-1)) (show k+n%k ≤ 2*k-1 by omega)
  exact mms_remainder_bound hk (by omega)

end MMSConjecture
