import MMSConjecture.BinomialQuadratic
import MMSConjecture.SingletonPolynomial
import MMSConjecture.Triples

namespace MMSConjecture

/-- Among sublists of a given length, the initial segment of a descending list has largest sum. -/
theorem sorted_subset_sum_le_take {l : List Int} (hs : l.Pairwise (· ≥ ·)) {j : Nat}
    {s : List Int} (hm : s ∈ sublistsOfLen j l) :
    j ≤ l.length ∧ s.sum ≤ (l.take j).sum := by
  induction l generalizing j s with
  | nil => cases j <;> simp_all [sublistsOfLen]
  | cons a l ih =>
    cases j with
    | zero => simp_all [sublistsOfLen]
    | succ j =>
      obtain ⟨hmax,hs⟩ := List.pairwise_cons.mp hs
      simp only [sublistsOfLen,List.mem_append,List.mem_map] at hm
      rcases hm with ⟨s,hm,rfl⟩ | hm
      · have ⟨hl,hh⟩ := ih hs hm
        simp; omega
      · have ⟨hl,hh⟩ := ih hs hm
        have h := hmax _ (List.getElem_mem (by omega : j < l.length))
        rw [List.take_succ_eq_append_getElem (by omega)] at hh
        simp only [List.sum_append,List.sum_cons,List.sum_nil,Int.add_zero] at hh
        simp; omega

private theorem suffix_sublist {k : Nat} {v s : List Int} (l : List Int)
    (h : s ∈ sublistsOfLen k v) : s ∈ sublistsOfLen k (l++v) := by
  induction l with
  | nil => simpa using h
  | cons a l ih => cases k with
    | zero => simpa [sublistsOfLen] using h
    | succ k => simp [sublistsOfLen,ih]

private theorem take_member {k : Nat} {v : List Int} (hk : k≤v.length) :
    v.take k ∈ sublistsOfLen k v := by
  induction k generalizing v with
  | zero => simp [sublistsOfLen]
  | succ k ih =>
    cases v with
    | nil => simp at hk
    | cons a v => simp only [List.length_cons] at hk; simp [sublistsOfLen,ih (by omega : k≤v.length)]

private theorem capped_score (j : Nat) (l : List Int) (t b : Int)
    (hm : ∀ s ∈ sublistsOfLen j l, t+s.sum ≤ b) :
    score j l t ≤ (countAt j l t : Int)*b := by
  unfold score countAt
  generalize sublistsOfLen j l = sets at hm ⊢
  induction sets with
  | nil => simp
  | cons s sets ih =>
    have hh := hm s (by simp)
    have ht := ih (fun u hu => hm u (by simp [hu]))
    by_cases h : 0 ≤ t+s.sum <;> simp [h,Int.add_mul] <;> omega

private theorem score_step (j : Nat) (a : Int) (xs : List Int) (t : Int) :
    score (j+1) (a::xs) t = score j xs (t+a) + score (j+1) xs t := by
  simp [score,sublistsOfLen,List.map_map,Function.comp_def,Int.add_assoc]

/-- Signed mass of the sets hitting the prefix, bounded by the count of those sets. -/
private theorem hit_cap (j : Nat) (p r : List Int) (t b : Int)
    (hb : ∀ s ∈ sublistsOfLen (j+1) (p++r), t+s.sum ≤ b) :
    score (j+1) (p++r) t - score (j+1) r t ≤
      ((countAt (j+1) (p++r) t : Int) - countAt (j+1) r t)*b := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ht := ih (fun s hs => hb s (by simp [sublistsOfLen,hs]))
    have ha := capped_score j (p++r) (t+a) b (by
      intro s hs
      have := hb (a::s) (by simp [sublistsOfLen,hs])
      simp at this; omega)
    rw [List.cons_append,score_step,count_step]
    simp only [Int.natCast_add]; grind

private theorem one_hit_score (p r : List Int) (j : Nat) (a b : Int)
    (ha : ∀ w ∈ p, w ≤ a) (hs : r.Pairwise (· ≥ ·))
    (hb : b ≥ a+(r.take j).sum) :
    (binom r.length j : Int)*p.sum +
      (p.length : Int)*(frequency r.length j : Int)*r.sum ≤
      ((p.map (fun w => countAt j r w)).sum : Int)*b := by
  induction p with
  | nil => simp
  | cons w p ih =>
    have ht := ih (fun v hv => ha v (by simp [hv]))
    have hw := ha w (by simp)
    have h := capped_score j r w b (by intro s hm; have := (sorted_subset_sum_le_take hs hm).2; omega)
    rw [score_eq] at h
    simp; grind

private theorem multi_cap (j : Nat) (p r : List Int) (b : Int)
    (hb : ∀ s ∈ sublistsOfLen (j+2) (p++r), s.sum ≤ b) :
    score (j+2) (p++r) 0 - score (j+2) r 0 -
      (p.map (fun w => score (j+1) r w)).sum ≤
    ((countAt (j+2) (p++r) 0:Int) - countAt (j+2) r 0 -
      ((p.map (fun w => countAt (j+1) r w)).sum:Int))*b := by
  induction p with
  | nil => simp
  | cons w p ih =>
    have ht := ih (fun s hs => hb s (by simp [sublistsOfLen,hs]))
    have hw := hit_cap j p r w b (by
      intro s hs
      have := hb (w::s) (by simp [sublistsOfLen,hs])
      simpa using this)
    rw [List.cons_append,score_step,count_step]
    simp only [Int.zero_add,List.map_cons,List.sum_cons,Int.natCast_add]
    grind only

private theorem single_mass (p r : List Int) (j : Nat) :
    (p.map (fun w => score j r w)).sum =
    (binom r.length j:Int)*p.sum + (p.length:Int)*(frequency r.length j:Int)*r.sum := by
  induction p with
  | nil => simp
  | cons w p ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    rw [ih,score_eq]; grind only

private theorem binom_gain (v d j : Nat) :
    binom v (j+1)+d*binom v j ≤ binom (v+d) (j+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := binom_mono (show v ≤ v+d by omega) j
    change binom v (j+1)+(d+1)*binom v j ≤ binom (v+d) j+binom (v+d) (j+1)
    rw [Nat.succ_mul]; omega

private theorem take_lower (l : List Int) (j : Nat) (hj : j < l.length)
    (hs : l.Pairwise (· ≥ ·)) : (j:Int)*l[j] ≤ (l.take j).sum := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      have hl : j < l.length := by simp at hj; omega
      have h := ih l hl (List.pairwise_cons.mp hs).2
      have ha := (List.pairwise_cons.mp hs).1 _ (List.getElem_mem hl)
      simp; grind only

private theorem tail_cap_positive {l : List Int} {k : Nat} (hs : l.Pairwise (· ≥ ·))
    (h : 0 < countAt k l 0) : 0 ≤ (l.take k).sum := by
  simp [countAt] at h
  obtain ⟨u,hu,hg⟩ := h
  exact Int.le_trans hg (sorted_subset_sum_le_take hs hu).2

private theorem positive_head {a : Int} {l : List Int} (ha : ∀ w ∈ l, w ≤ a)
    (hs : 0 ≤ a+l.sum) (hbad : ∃ b r, l.Perm (b++r) ∧ a+b.sum < 0) : 0 < a := by
  obtain ⟨b,r,hp,hb⟩ := hbad
  have h := int_sum_perm hp
  rw [List.sum_append] at h
  apply Classical.byContradiction
  intro hn
  have hm : ∀ w ∈ r, w ≤ 0 := fun w hw => by
    have := ha w (hp.mem_iff.mpr (List.mem_append_right b hw)); omega
  have hsum (v : List Int) (hv : ∀ w ∈ v, w ≤ 0) : v.sum ≤ 0 := by
    induction v with
    | nil => simp
    | cons w v ih =>
      have := hv w (by simp)
      have := ih (fun u hu => hv u (by simp [hu]))
      simp; omega
  have := hsum r hm; omega


set_option maxHeartbeats 2000000 in
/-- MMS holds for every positive k when 10n ≥ 33k². -/
theorem mms_quadratic_33_over_10 {n k : Nat} (hk : 1 ≤ k)
    (hn : 33*k*k ≤ 10*n) : MMSHolds n k := by
  by_cases h4 : k < 4
  · by_cases h3 : k=3
    · subst k; exact mms_triples (by omega)
    apply mms_cubic_bound hk
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> omega
  have hnum := quadratic_budgets_33 (by omega : 4 ≤ k) hn
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, n=q+2 := ⟨n-2,by grind⟩
  let k := j+2
  let n := q+2
  have hlarge : 3*k ≤ n := by dsimp [k,n]; grind
  apply mms_of_sorted
  intro ws hl hsort hsum
  cases ws with
  | nil => simp at hl
  | cons a l =>
    let ws := a::l
    let G := countAt k ws 0
    let T := binom (q+1) (j+1)
    let E := binom q j
    let H := binom q (j+1)
    let B := (ws.take k).sum
    let S := countAt (j+1) l a
    change T ≤ G
    apply Classical.byContradiction
    intro hfail
    have hG : G < T := by omega
    have hT : 0 < (T:Int) := by omega
    have hlen : l.length = q+1 := by simp at hl; omega
    have hws : ws.length = n := hl
    have hmax := (List.pairwise_cons.mp hsort).1
    change 0 ≤ a+l.sum at hsum
    have htot : 0 ≤ ws.sum := hsum
    have hcount : G = S + countAt k l 0 := by simp [G,k,ws,count_step,S]
    have hH : T=E+H := by rfl
    let D := binom (n-2*k) (j+1)
    dsimp only at hnum
    have hbadstar : S < binom l.length (j+1) := by rw [hlen]; change S < T; omega
    obtain ⟨b,r,hp,hb,hneg⟩ := bad_split _ _ _ hbadstar
    have ha := positive_head hmax hsum ⟨b,r,hp,hneg⟩
    have hstar : (H:Int)*a ≤ (S:Int)*B := by
      have h := capped_score (j+1) l a B (by
        intro u hu
        exact (sorted_subset_sum_le_take hsort (j:=j+2) (s:=a::u) (by simp [sublistsOfLen,hu])).2)
      rw [score_eq,hlen] at h
      change (T:Int)*a+(E:Int)*l.sum ≤ (S:Int)*B at h
      have := Int.mul_nonneg (show 0 ≤ (E:Int) by omega) hsum
      rw [hH] at h; simp only [Int.natCast_add] at h; grind
    have hHpos : 0 < (H:Int) := by
      have := binom_pos q (j+1) (by dsimp [n,k] at hlarge; omega)
      dsimp [H]; omega
    have hB : 0 < B := by
      have := Int.mul_pos hHpos ha
      apply Classical.byContradiction
      intro h
      have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (S:Int) by omega) (show B ≤ 0 by omega)
      omega
    -- A negative star member leaves a positive divisible sublist off the star.
    let m := k*(n/k-1)
    have hmod := Nat.mod_lt n (show 0 < k by dsimp [k]; omega)
    have hdiv := Nat.mod_add_div n k
    have hquot : 2 ≤ n/k := (Nat.le_div_iff_mul_le (by dsimp [k]; omega)).mpr (by omega)
    have hm : m+k+n%k=n := by
      have he : (n/k-1).succ=n/k := by omega
      dsimp [m]; rw [← Nat.mul_succ,he,Nat.add_comm]; exact hdiv
    have hmpos : 0 < m := Nat.mul_pos (by dsimp [k]; omega) (by omega)
    have hr := int_sum_perm hp
    rw [List.sum_append] at hr
    have hrl := hp.length_eq
    simp only [List.length_append,hlen,hb] at hrl
    obtain ⟨c,t,hpt,ht,hgood⟩ := trim r (by omega) m (by dsimp [k,n] at hm; omega)
    have hrest := mms_list_iff.mp (mms_of_dvd hmpos (show 0 < k by dsimp [k]; omega)
      (show k ∣ m from ⟨_,rfl⟩)) t ht hgood
    have hct : countAt k t 0 ≤ countAt k l 0 := by
      rw [countAt_perm hp]
      apply Nat.le_trans _ (count_le_prepend _ _ _ _)
      rw [countAt_perm hpt]; exact count_le_prepend _ _ _ _
    have hsmall : S+D ≤ T := by
      have hmono : D ≤ binom (m-1) (j+1) := binom_mono
        (show n-2*k ≤ m-1 by omega) _
      change binom (m-1) (j+1) ≤ countAt k t 0 at hrest
      omega
    let p := ws.take k
    let v := ws.drop k
    let u := p ++ v.take (j+1)
    let z := v.drop (j+1)
    let C := a + (v.take (j+1)).sum
    have hpv : p++v=ws := List.take_append_drop _ _
    have huz : u++z=ws := by
      dsimp [u,z]; rw [List.append_assoc,List.take_append_drop,hpv]
    have hpl : p.length=k := by simp [p,hws,show k ≤ n by omega]
    have hvl : v.length=n-k := by simp [v,hws]
    have hzl : z.length=n-(2*k-1) := by
      simp only [z,List.length_drop,hvl]; dsimp [k] at *; omega
    have hvlen : v.length = (n-k-1)+1 := by omega
    have hzlen : z.length = (n-2*k)+1 := by omega
    have hvsum : B+v.sum=ws.sum := by rw [← hpv,List.sum_append]
    have husum : u.sum=B+C-a := by simp [u,B,p,C]; omega
    have hzsum : u.sum+z.sum=ws.sum := by exact (List.sum_append (l₁:=u) (l₂:=z)).symm.trans (congrArg List.sum huz)
    let V := binom v.length (j+1)
    let F := binom (n-k-1) j
    let I := (p.map (fun w => countAt (j+1) v w)).sum
    let R := frequency v.length k
    have hfreq : frequency v.length (j+1)=F := by rw [hvlen]; rfl
    have hVR : V=F+R := by dsimp [V,R,k]; rw [hvlen]; rfl
    have hg : R+k*F ≤ T := by
      have hh := binom_gain (n-k-1) k j
      rw [show n-k-1+k=q+1 by dsimp [n] at *; omega] at hh
      dsimp [R,k]; rw [hvlen]; exact hh
    have hmulti : ((k:Int)-1)*F ≤ (G:Int)-I := by
      have hh := multi_cap j p v B (by rw [hpv]; intro s h; exact (sorted_subset_sum_le_take hsort h).2)
      rw [single_mass,hpv,score_eq,score_eq,hpl,hfreq] at hh
      have hfw : frequency ws.length (j+2)=T := by rw [hws]; rfl
      rw [hfw] at hh
      simp only [Int.mul_zero,Int.zero_add] at hh
      change (T:Int)*ws.sum-(R:Int)*v.sum-((V:Int)*B+(k:Int)*F*v.sum) ≤
        ((G:Int)-countAt k v 0-I)*B at hh
      have hcast : (R:Int)+(k:Int)*F ≤ T := by exact_mod_cast hg
      have hcoef : 0 ≤ (T:Int)-R-(k:Int)*F := by omega
      have hw := Int.mul_nonneg hcoef htot
      have he := Int.mul_nonneg (show 0 ≤ (countAt k v 0:Int) by omega) (Int.le_of_lt hB)
      have hvr : (V:Int)=(F:Int)+R := by exact_mod_cast hVR
      apply Int.le_of_mul_le_mul_right (a:=B) _ hB
      rw [hvr] at hh
      rw [← hvsum] at hh hw
      grind only
    have hlV : (738*(k:Int)+370)*(T:Int) ≤ 1000*(k:Int)*V := by
      dsimp [V]; rw [hvl]; exact hnum.2.1
    have hlF : 33*(k:Int)*F ≤ 10*V := by
      dsimp [V]; rw [hvl]; exact hnum.2.2
    have hC : B ≤ 2*C := by
      have hh := one_hit_score p v (j+1) a (max C 0) (by
        intro w hw
        have hh : w ∈ ws := hpv ▸ List.mem_append_left v hw
        rcases List.mem_cons.mp hh with rfl | hh
        · omega
        · exact hmax _ hh) hsort.drop (by dsimp [C]; omega)
      rw [hpl,hfreq] at hh
      change (V:Int)*B+(k:Int)*F*v.sum ≤ (I:Int)*max C 0 at hh
      have hif := Int.mul_nonneg (show 0 ≤ (k:Int)-1 by dsimp [k]; omega) (show 0≤(F:Int) by omega)
      have hgcap := Int.mul_le_mul_of_nonneg_right (show (I:Int) ≤ (T:Int) by omega)
        (show 0 ≤ max C 0 by omega)
      have hw := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (k:Int) by omega)
          (show 0 ≤ (F:Int) by omega)) (show 0 ≤ B+v.sum by omega)
      have hlow : ((V:Int)-(k:Int)*F)*B ≤ (T:Int)*max C 0 := by grind only
      have h₁ := Int.mul_le_mul_of_nonneg_left hlF (show 0≤2000*(k:Int) by omega)
      have h₂ := Int.mul_le_mul_of_nonneg_left hlV (by decide : (0:Int)≤46)
      have h₃ := Int.mul_nonneg (by omega : 0≤(k:Int)) (by omega : 0≤(T:Int))
      have hv : (T:Int)≤2*((V:Int)-(k:Int)*F) := by
        apply Int.le_of_mul_le_mul_left (a:=33000*(k:Int)) _ (by dsimp [k]; omega)
        grind only
      have := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt hB)
      have hh' : B ≤ 2*max C 0 := by
        apply Int.le_of_mul_le_mul_left (a:=(T:Int)) _ hT; grind only
      by_cases h : C≤0
      · rw [Int.max_eq_right h] at hh'; omega
      · simpa [Int.max_eq_left (by omega : 0≤C)] using hh'
    let x := l[j+1]'(by dsimp [k,n] at hlarge; omega)
    let P := (l.take k).sum
    have hP : P=B-a+x := by
      change (l.take ((j+1)+1)).sum = (a+(l.take (j+1)).sum)-a+l[j+1]'(_ )
      rw [List.take_succ_eq_append_getElem (by dsimp [k,n] at hlarge; omega : j+1 < l.length)]
      simp only [List.sum_append,List.sum_cons,List.sum_nil]; omega
    have hdx : 0 ≤ a-x := by have := hmax _ (List.getElem_mem (by dsimp [k,n] at hlarge; omega : j+1 < l.length)); dsimp [x]; omega
    have hx : (k:Int)*x ≤ B := by
      have hh := take_lower ws k (by rw [hws]; omega) hsort
      exact hh
    have hDpos := binom_pos (n-2*k) (j+1) (by dsimp [k] at hlarge ⊢; omega)
    have hPpos : 0 ≤ P := by
      apply tail_cap_positive (List.pairwise_cons.mp hsort).2
      change binom (m-1) (j+1) ≤ countAt k t 0 at hrest
      have := binom_mono (show n-2*k ≤ m-1 by omega) (j+1)
      omega
    let tailPrefix := l.take (j+1) ++ v.take (j+1)
    have htu : u=a::tailPrefix := by rfl
    have htl : tailPrefix++z=l := by
      rw [htu,List.cons_append] at huz; exact (List.cons.inj huz).2
    have hcap := hit_cap (j+1) tailPrefix z 0 P (by
      rw [htl]; intro s hs; simpa using (sorted_subset_sum_le_take (List.pairwise_cons.mp hsort).2 hs).2)
    rw [htl] at hcap
    have hstarcap := capped_score (j+1) l a B (by
      intro s hs; exact (sorted_subset_sum_le_take hsort (j:=j+2) (s:=a::s) (by simp [sublistsOfLen,hs])).2)
    have hscore : score k ws 0 = score (j+1) l a + score k l 0 := by simp [ws,k,score_step]
    have hmass : score k ws 0-score k z 0 ≤ (S:Int)*B+((G:Int)-S)*P := by
      have := Int.mul_nonneg (show 0 ≤ (countAt k z 0:Int) by omega) hPpos
      have hc : (G:Int)=(S:Int)+countAt k l 0 := by exact_mod_cast hcount
      change score (j+1) l a ≤ (S:Int)*B at hstarcap
      change score k l 0-score k z 0 ≤ ((countAt k l 0:Int)-countAt k z 0)*P at hcap
      grind only
    have hfw : frequency ws.length k=T := by rw [hws]; rfl
    have hfz : frequency z.length k=D := by rw [hzlen]; rfl
    rw [score_eq,score_eq,hfw,hfz] at hmass
    simp only [Int.mul_zero,Int.zero_add] at hmass
    have hdt : D ≤ T := binom_mono (show n-2*k ≤ q+1 by dsimp [n,k]; omega) _
    have hw := Int.mul_nonneg (show 0 ≤ (T:Int)-D by omega) htot
    have hstrict : (S:Int)*B+((G:Int)-S)*P < (T:Int)*B-(D:Int)*(a-x) := by
      have hd : D ≤ countAt k l 0 := by
        have hh := binom_mono (show n-2*k ≤ m-1 by omega) (j+1)
        change binom (m-1) (j+1) ≤ countAt k t 0 at hrest
        dsimp [D]; omega
      have := Int.mul_le_mul_of_nonneg_right (show (D:Int) ≤ (G:Int)-S by omega) hdx
      have := Int.mul_lt_mul_of_pos_right (show (G:Int)<T by omega) hB
      rw [hP]; grind only
    have hub : (D:Int)*(B+C-x) < (T:Int)*B := by
      rw [← hzsum] at hmass hw
      rw [husum] at hmass hw
      grind only
    have hCpos : 0 < C := by omega
    have hmaxp (w) (hw : w ∈ p) : w ≤ a := by
      have hh : w ∈ ws := hpv ▸ List.mem_append_left v hw
      rcases List.mem_cons.mp hh with rfl | hh
      · omega
      · exact hmax _ hh
    have hone := one_hit_score p v (j+1) a C hmaxp hsort.drop (by dsimp [C]; omega)
    rw [hpl,hfreq] at hone
    change (V:Int)*B+(k:Int)*F*v.sum ≤ (I:Int)*C at hone
    have hIC : ((V:Int)-(k:Int)*F)*B ≤ (I:Int)*C := by
      have := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (k:Int) by omega) (show 0 ≤ (F:Int) by omega)) (show 0 ≤ B+v.sum by omega)
      grind only
    let J := countAt (j+1) v a
    have hcj := capped_score (j+1) v a C (by
      intro s hs; exact Int.add_le_add_left (sorted_subset_sum_le_take hsort.drop hs).2 a)
    change score (j+1) v a ≤ (J:Int)*C at hcj
    have hJC : (V:Int)*a-(F:Int)*B ≤ (J:Int)*C := by
      have hh := hcj; rw [score_eq,hfreq] at hh
      change (V:Int)*a+(F:Int)*v.sum ≤ (J:Int)*C at hh
      have := Int.mul_nonneg (show 0 ≤ (F:Int) by omega) (show 0 ≤ B+v.sum by omega)
      grind only
    have totalLow : (D:Int)*(B+C-a) ≤ score k ws 0-score k z 0 := by
      rw [score_eq,score_eq,hfw,hfz]
      rw [← hzsum,husum] at hw
      rw [← hzsum,husum]
      grind only
    have hcutv : v.take (j+1) ++ z = v := List.take_append_drop _ _
    have hstrictG := Int.mul_lt_mul_of_pos_right (show (G:Int)<T by omega) hB
    have smallCap : (D:Int)*(B+C-a)+(I:Int)*(B-C) < (T:Int)*B := by
      have hm := multi_cap j p v B (by rw [hpv]; intro s hs; exact (sorted_subset_sum_le_take hsort hs).2)
      rw [hpv,single_mass,hpl,hfreq] at hm
      change score k ws 0-score k v 0-((V:Int)*B+(k:Int)*F*v.sum) ≤
        ((G:Int)-countAt k v 0-I)*B at hm
      have hvz := hit_cap (j+1) (v.take (j+1)) z 0 B (by
        rw [hcutv]; intro s hs
        have prepend (p' : List Int) : s ∈ sublistsOfLen (j+2) (p'++v) := by
          induction p' with
          | nil => exact hs
          | cons w p' ih => simp [sublistsOfLen,ih]
        have hh := prepend p
        rw [hpv] at hh
        simpa only [Int.zero_add] using (show s.sum ≤ B from (sorted_subset_sum_le_take hsort hh).2))
      rw [hcutv] at hvz
      have hz := Int.mul_nonneg (show 0 ≤ (countAt k z 0:Int) by omega) (Int.le_of_lt hB)
      change score k v 0-score k z 0 ≤ ((countAt k v 0:Int)-countAt k z 0)*B at hvz
      grind only
    have htail : l.take (j+1) ++ v=l := List.take_append_drop _ _
    have bigCap : (D:Int)*(B+C-x)+(J:Int)*(B-C) < (T:Int)*B := by
      have hm := hit_cap j (l.take (j+1)) v a B (by
        rw [htail]; intro s hs
        exact (sorted_subset_sum_le_take hsort (j:=j+2) (s:=a::s) (by simp [sublistsOfLen,hs])).2)
      rw [htail] at hm
      change score (j+1) l a-score (j+1) v a ≤ ((S:Int)-J)*B at hm
      have hz := Int.mul_nonneg (show 0 ≤ (countAt k z 0:Int) by omega) hPpos
      have hc : (G:Int)=(S:Int)+countAt k l 0 := by exact_mod_cast hcount
      change score k l 0-score k z 0 ≤ ((countAt k l 0:Int)-countAt k z 0)*P at hcap
      grind only
    have hv : V ≤ T := by dsimp [V,T]; rw [hvl]; apply binom_mono; dsimp [k,n]; omega
    have hk4 : 4≤(k:Int) := by dsimp [k]; omega
    have hxc : x≤C := by
      have := Int.mul_le_mul_of_nonneg_right hk4 (by omega : 0≤C)
      apply Int.le_of_mul_le_mul_left (a:=(k:Int)) _ (by omega)
      omega
    have hcb : C≤B := by
      have htop := sorted_subset_sum_le_take hsort (j:=j+2) (s:=a::v.take (j+1)) (by
        simp only [sublistsOfLen,List.mem_append,List.mem_map,List.cons.injEq]
        left; refine ⟨v.take (j+1),?_,True.intro,rfl⟩
        rw [← htail]
        apply suffix_sublist (l.take (j+1))
        exact take_member (by rw [hvl]; dsimp [k,n] at hlarge; omega))
      exact htop.2
    exact singleton_capacity_contradiction (k:Int) T D V F B C x a I J hk4 hT hB hCpos (by omega)
      (by omega) (by omega) hcb hx hnum.1 hlV hlF (by exact_mod_cast hv) hIC hJC smallCap bigCap

theorem mms_quadratic_7_over_2 {n k : Nat} (hk : 1 ≤ k)
    (hn : 7*k*k ≤ 2*n) : MMSHolds n k := by
  apply mms_quadratic_33_over_10 hk
  rw [Nat.mul_assoc] at hn ⊢; omega

/-- Round 3's rational coefficient follows from the singleton estimate. -/
theorem mms_quadratic_19_over_5 {n k : Nat} (hk : 1 ≤ k)
    (hn : 19*k*k ≤ 5*n) : MMSHolds n k := by
  rw [Nat.mul_assoc] at hn
  apply mms_quadratic_7_over_2 hk
  rw [Nat.mul_assoc]; omega

/-- The rational split bound implies the integer target for coefficient four. -/
theorem mms_quadratic_four : MMS_QuadBound 4 := by
  intro k n hk hn
  apply mms_quadratic_19_over_5 hk
  grind only

theorem mms_quadratic_five : MMS_QuadBound 5 := by
  intro k n hk hn
  apply mms_quadratic_four k n hk
  grind only

theorem mms_quadratic_149_over_25 {n k : Nat} (hk : 1 ≤ k)
    (hn : 149*k*k ≤ 25*n) : MMSHolds n k := by
  apply mms_quadratic_19_over_5 hk
  grind only

theorem mms_quadratic_six : MMS_QuadBound 6 := by
  intro k n hk hn
  apply mms_quadratic_149_over_25 hk
  grind only

/-- The first Round 2 rational target follows from the sharper coefficient six. -/
theorem mms_quadratic_rational {n k : Nat} (hk : 1 ≤ k)
    (hn : 41*k*k ≤ 6*n) : MMSHolds n k := by
  apply mms_quadratic_six k n hk
  grind only

theorem mms_quadratic_seven : MMS_QuadBound 7 := by
  intro k n hk hn
  apply mms_quadratic_rational hk
  grind

end MMSConjecture
