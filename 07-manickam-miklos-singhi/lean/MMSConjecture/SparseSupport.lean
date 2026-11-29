import MMSConjecture.Averaging
import MMSConjecture.Counterexamples

namespace MMSConjecture

private theorem shift_perm {p a : Nat} (ha : a < p) :
    ((List.range p).map (fun i => (a+i)%p)).Perm (List.range p) := by
  let b := p-a
  have hab : a+b = p := by dsimp [b]; omega
  have hba : b+a = p := by omega
  have h₁ : List.range p = List.range b ++ (List.range a).map (fun i => b+i) := by
    simpa only [hba] using (List.range_add (n:=b) (m:=a))
  have h₂ : List.range p = List.range a ++ (List.range b).map (fun i => a+i) := by
    simpa only [hab] using (List.range_add (n:=a) (m:=b))
  conv => lhs; rw [h₁,List.map_append,List.map_map]
  rw [h₂]
  have hleft : (List.range b).map (fun i => (a+i)%p) = (List.range b).map (fun i => a+i) := by
    apply List.map_congr_left; intro i hi
    exact Nat.mod_eq_of_lt (by have := List.mem_range.mp hi; omega)
  have hright : (List.range a).map ((fun i => (a+i)%p) ∘ (fun i => b+i)) = List.range a := by
    conv => rhs; rw [← List.map_id (l:=List.range a)]
    apply List.map_congr_left; intro i hi
    have hi' := List.mem_range.mp hi
    simp [← Nat.add_assoc,hab,Nat.mod_eq_of_lt (show i < p by omega)]
  rw [hleft,hright]
  exact List.perm_append_comm

private def covers (p s i a : Nat) := decide ((a+i)%p < s)

private theorem range_lt_count {p s : Nat} (hs : s ≤ p) :
    (List.range p).countP (fun a => decide (a < s)) = s := by
  induction p with
  | zero => simp_all
  | succ p ih =>
    rw [List.range_succ,List.countP_append]
    by_cases he : s=p+1
    · subst s
      have h : ((List.range p).filter (fun a => decide (a < p+1))) = List.range p :=
        List.filter_eq_self.mpr (fun _ ha => decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp ha)))
      rw [List.countP_eq_length_filter,h]; simp
    · simp [ih (by omega),show ¬ p < s by omega]

private theorem cover_col {p s a : Nat} (ha : a < p) (hs : s ≤ p) :
    (List.range p).countP (fun i => covers p s i a) = s := by
  have h := (shift_perm ha).countP_eq (p := fun v => decide (v<s))
  rw [List.countP_map,range_lt_count hs] at h
  exact h

private def negSlots (t : Nat) : Nat → List Nat
  | 0 => []
  | p+1 => negSlots t p ++ List.replicate t p

private theorem neg_len (t p : Nat) : (negSlots t p).length = p*t := by
  induction p <;> simp_all [negSlots,Nat.succ_mul]

private theorem neg_count (t p i : Nat) : (negSlots t p).countP (fun a => a == i) =
    if i < p then t else 0 := by
  induction p with
  | zero => simp [negSlots]
  | succ p ih =>
    simp only [negSlots,List.countP_append,List.countP_replicate,ih]
    by_cases he : p = i
    · subst i; simp
    · simp [he,show (i < p+1) ↔ i < p by omega]

private theorem single_label (p a : Nat) :
    (List.range p).countP (fun i => a == i) ≤ 1 := by
  have h : (List.range p).countP (fun i => a == i) = if a < p then 1 else 0 := by
    induction p with
    | zero => simp
    | succ p ih =>
      by_cases he : a=p
      · subst a; simp [List.range_succ,ih]
      · simp [List.range_succ,ih,he,show (a < p+1) ↔ a < p by omega]
  rw [h]; split <;> decide

private def isum (l : List α) (f : α → Int) := (l.map f).sum

private theorem isum_add (l : List α) (f g : α → Int) :
    isum l (fun a => f a+g a) = isum l f + isum l g := by
  induction l with
  | nil => simp [isum]
  | cons a l ih => simp [isum] at ih ⊢; omega

private theorem isum_zero (l : List α) : isum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => change 0 + isum l (fun _ => 0) = 0; omega

private theorem isum_swap (x : List α) (y : List β) (f : α → β → Int) :
    isum x (fun a => isum y (f a)) = isum y (fun b => isum x (fun a => f a b)) := by
  induction x with
  | nil =>
    change 0 = isum y (fun _ => 0)
    exact (isum_zero y).symm
  | cons a x ih =>
    change isum y (f a) + isum x _ = isum y (fun b => f a b + isum x (fun a => f a b))
    rw [isum_add,ih]

private theorem isum_if (l : List α) (f : α → Bool) (w : Int) :
    isum l (fun a => if f a then w else 0) = (l.countP f : Int)*w := by
  induction l with
  | nil => simp [isum]
  | cons a l ih => cases h : f a <;> simp [isum,h,Int.add_mul] at ih ⊢ <;> omega

private theorem isum_le (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a ≤ g a) :
    isum l f ≤ isum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    exact Int.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem isum_neg (l : List α) (f : α → Int) (hne : l ≠ []) (h : ∀ a ∈ l, f a < 0) :
    isum l f < 0 := by
  cases l with
  | nil => contradiction
  | cons a l =>
    have ha := h a (by simp)
    have ht := isum_le l f (fun _ => 0) (fun b hb => Int.le_of_lt (h b (by simp [hb])))
    have hz : isum l (fun _ => 0) = 0 := isum_zero l
    change f a + isum l f < 0
    omega

private theorem cover_local (p s : Nat) (hs : 0 < s) (hsp : s ≤ p)
    (u v : List (Nat × Int)) (hp : ∀ z ∈ u, z.1 < p) (hu : ∀ z ∈ u, 0 ≤ z.2)
    (hv : ∀ z ∈ v, z.2 ≤ 0) (htotal : 0 ≤ isum u Prod.snd + isum v Prod.snd) :
    s ≤ ((List.range p).filter (fun i => decide (0 ≤
      isum u (fun z => if covers p s i z.1 then z.2 else 0) +
      isum v (fun z => if z.1 == i then z.2 else 0)))).length := by
  let val := fun i => isum u (fun z => if covers p s i z.1 then z.2 else 0) +
    isum v (fun z => if z.1 == i then z.2 else 0)
  let good := fun i => decide (0 ≤ val i)
  let bad := (List.range p).filter (fun i => !(good i))
  change s ≤ ((List.range p).filter good).length
  by_cases h : s ≤ ((List.range p).filter good).length
  · exact h
  have hdeg (a : Nat) (ha : a < p) : 0 < bad.countP (fun i => covers p s i a) := by
    by_cases he : bad.countP (fun i => covers p s i a) = 0
    · have hn := List.countP_eq_zero.mp he
      have hle : (List.range p).countP (fun i => covers p s i a) ≤ (List.range p).countP good := by
        apply List.countP_mono_left
        intro i hi hcov
        cases hg : good i
        · exact False.elim (hn i (List.mem_filter.mpr ⟨hi,by simp [hg]⟩) hcov)
        · rfl
      rw [cover_col ha hsp,List.countP_eq_length_filter] at hle; omega
    · omega
  have hn (a : Nat) : bad.countP (fun i => a == i) ≤ 1 :=
    Nat.le_trans List.filter_sublist.countP_le (single_label p a)
  have hbp := hdeg 0 (by omega)
  have hneg := isum_neg bad val (by intro he; simp [he] at hbp) (fun i hi => by
    have hmem := (List.mem_filter.mp hi).2
    simpa [good] using hmem)
  have hab : isum u Prod.snd + isum v Prod.snd ≤ isum bad val := by
    unfold val
    rw [isum_add,isum_swap,isum_swap bad v]
    apply Int.add_le_add
    · apply isum_le
      intro z hz; rw [isum_if]
      have hd := hdeg z.1 (hp z hz)
      have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ bad.countP (fun i => covers p s i z.1) by omega) (hu z hz)
      simpa using this
    · apply isum_le
      intro z hz; rw [isum_if]
      have hd := hn z.1
      have := Int.mul_le_mul_of_nonpos_right (show (bad.countP (fun i => z.1 == i) : Int) ≤ 1 by omega) (hv z hz)
      simpa using this
  omega

/-- Counts k-subsets in the layer selecting s entries from xs and t from ys (k=s+t).
    This layer already attains its share of a star whenever the negative pool can
    supply p disjoint t-sets, where p is the size of the nonnegative pool. -/
theorem sparse_layer (xs ys : List Int) {s t : Nat} (hs : 0 < s) (hp : 0 < xs.length)
    (hcap : xs.length*t ≤ ys.length) (hx : ∀ a ∈ xs, 0 ≤ a) (hy : ∀ a ∈ ys, a ≤ 0)
    (hsum : 0 ≤ xs.sum+ys.sum) :
    binom (xs.length-1) (s-1) * binom ys.length t ≤ selectValue (countAt t ys) s xs 0 := by
  by_cases hsp : s ≤ xs.length
  · let p := xs.length
    let P := List.range p
    let N := negSlots t p ++ List.replicate (ys.length-p*t) p
    let E := P.map (fun i => (covers p s i,fun a => a == i))
    have htn : t ≤ ys.length := by
      have h := Nat.mul_le_mul_right t hp
      simp at h; omega
    apply layer_of_incidence xs ys P N E s t (by simp [P,p]) (by simp [N,neg_len,p]; omega)
      (by simp [E,P,p]) hs hsp htn
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hi' := List.mem_range.mp hi
      constructor
      · have h := cover_col hi' hsp
        change (List.range p).countP (fun a => decide ((a+i)%p < s)) = s
        simpa only [covers,Nat.add_comm i] using h
      · simp [N,neg_count,hi',List.countP_replicate,show p ≠ i by omega]
    · intro u v hu hux _ hvy
      have hl := cover_local p s hs hsp u v (fun z hz => List.mem_range.mp
        (hu.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)))
        (fun z hz => hx z.2 (hux ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
        (fun z hz => hy z.2 (hvy ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
        (by change 0 ≤ (u.map Prod.snd).sum + (v.map Prod.snd).sum; rw [hux,hvy]; exact hsum)
      simpa [E,P,List.filter_map,Function.comp_def,isum] using hl
  · rw [binom_gt _ _ (by omega),Nat.zero_mul]; omega

private def diagonal : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | k+1, f => f 0 (k+1) + diagonal k (fun i j => f (i+1) j)

private theorem diagonal_add (k : Nat) (f g : Nat → Nat → Nat) :
    diagonal k (fun i j => f i j + g i j) = diagonal k f + diagonal k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [diagonal,ih]; ac_rfl

private theorem diagonal_le (k : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ i j, i+j=k → f i j ≤ g i j) : diagonal k f ≤ diagonal k g := by
  induction k generalizing f g with
  | zero => exact h 0 0 rfl
  | succ k ih =>
    apply Nat.add_le_add (h 0 (k+1) (by omega))
    exact ih _ _ (fun i j he => h (i+1) j (by omega))

private theorem diagonal_zero (k : Nat) : diagonal k (fun _ _ => 0) = 0 := by
  induction k <;> simp_all [diagonal]

private theorem diagonal_binom (p q k : Nat) :
    diagonal k (fun i j => binom p i * binom q j) = binom (p+q) k := by
  induction p generalizing k with
  | zero => cases k <;> simp [diagonal,binom,diagonal_zero]
  | succ p ih =>
    cases k with
    | zero => simp [diagonal,binom]
    | succ k =>
      have h := ih (k+1)
      change binom p 0 * binom q (k+1) + diagonal k (fun i j => binom p (i+1)*binom q j) = _ at h
      rw [show p+1+q = (p+q)+1 by omega,binom]
      change binom (p+1) 0 * binom q (k+1) +
        diagonal k (fun i j => (binom p i+binom p (i+1))*binom q j) = _
      simp only [Nat.add_mul,diagonal_add,ih,binom,Nat.one_mul] at h ⊢
      omega

private theorem diagonal_count (xs ys : List Int) (k : Nat) (w : Int) :
    diagonal k (fun i j => selectValue (countAt j ys) i xs w) = countAt k (xs++ys) w := by
  induction xs generalizing k w with
  | nil => cases k <;> simp [diagonal,selectValue,diagonal_zero]
  | cons x xs ih =>
    cases k with
    | zero => simp [diagonal,selectValue,countAt,sublistsOfLen]
    | succ k =>
      have h := ih (k+1) w
      simp only [diagonal,selectValue] at h
      rw [List.cons_append,count_step]
      change countAt (k+1) ys w + diagonal k (fun i j =>
        selectValue (countAt j ys) i xs (w+x) + selectValue (countAt j ys) (i+1) xs w) = _
      rw [diagonal_add,ih]; omega

private theorem diagonal_last (k : Nat) (f : Nat → Nat) :
    diagonal k (fun i j => if j = 0 then f i else 0) = f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp [diagonal,ih]

private theorem positive_layer (xs ys : List Int) (k : Nat) (w : Int)
    (hx : ∀ a ∈ xs, 0 ≤ a) (hw : 0 ≤ w) :
    selectValue (countAt 0 ys) k xs w = binom xs.length k := by
  induction xs generalizing k w with
  | nil => cases k <;> simp [selectValue,countAt,sublistsOfLen,hw,binom]
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht := fun b (hb : b ∈ xs) => hx b (by simp [hb])
    cases k with
    | zero => simp [selectValue,countAt,sublistsOfLen,hw,binom]
    | succ k => simp only [selectValue,List.length_cons,binom,ih k (w+a) ht (by omega),ih (k+1) w ht hw]

/-- Sharp fixed-support lower bound. All-positive subsets in the last layer
    contribute the extra binomial term. -/
theorem sparse_pool_sharp_bound (xs ys : List Int) {k : Nat} (hk : 0 < k) (hp : 0 < xs.length)
    (hcap : xs.length*(k-1) ≤ ys.length) (hx : ∀ a ∈ xs, 0 ≤ a) (hy : ∀ a ∈ ys, a ≤ 0)
    (hsum : 0 ≤ xs.sum+ys.sum) :
    binom ((xs++ys).length-1) (k-1) + binom (xs.length-1) k ≤ countAt k (xs++ys) 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one] at hcap
    have h := diagonal_le k
      (fun i j => binom (xs.length-1) i * binom ys.length j +
        (if j=0 then binom (xs.length-1) (i+1) else 0))
      (fun i j => selectValue (countAt j ys) (i+1) xs 0) (by
        intro i j hij
        cases j with
        | zero =>
          rw [positive_layer xs ys _ 0 hx (by decide)]
          obtain ⟨m,hm⟩ : ∃ m, xs.length = m+1 := ⟨xs.length-1,by omega⟩
          simp [hm,binom]
        | succ j =>
          simp only [Nat.succ_ne_zero,ite_false,Nat.add_zero]
          have hh := Nat.mul_le_mul_left xs.length (show j+1 ≤ k by omega)
          exact sparse_layer xs ys (Nat.zero_lt_succ _) hp (by omega) hx hy hsum)
    rw [diagonal_add,diagonal_binom,diagonal_last] at h
    rw [← diagonal_count,diagonal,List.length_append,show xs.length+ys.length-1=xs.length-1+ys.length by omega]
    exact Nat.le_trans h (Nat.le_add_left _ _)

/-- Arbitrary magnitudes are allowed. Each nonnegative entry needs room for k−1
    entries from the nonpositive pool. -/
theorem sparse_pool_bound (xs ys : List Int) {k : Nat} (hk : 0 < k) (hp : 0 < xs.length)
    (hcap : xs.length*(k-1) ≤ ys.length) (hx : ∀ a ∈ xs, 0 ≤ a) (hy : ∀ a ∈ ys, a ≤ 0)
    (hsum : 0 ≤ xs.sum+ys.sum) :
    binom ((xs++ys).length-1) (k-1) ≤ countAt k (xs++ys) 0 := by
  have h := sparse_pool_sharp_bound xs ys hk hp hcap hx hy hsum
  omega

private theorem select_replicate (F : Int → Nat) (m k : Nat) (v w : Int) :
    selectValue F k (List.replicate m v) w = binom m k * F (w+(k:Int)*v) := by
  induction m generalizing k w with
  | zero => cases k <;> simp [selectValue,binom]
  | succ m ih =>
    cases k with
    | zero => simp [selectValue,binom]
    | succ k =>
      rw [List.replicate_succ]
      simp only [selectValue,ih,binom,Int.natCast_succ,Int.add_mul,Int.one_mul,Nat.add_mul]
      rw [show w+v+k*v = w+(k*v+v) by omega]

private theorem diagonal_eq (k : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ i j, i+j=k → f i j = g i j) : diagonal k f = diagonal k g :=
  Nat.le_antisymm (diagonal_le _ _ _ fun i j he => Nat.le_of_eq (h i j he))
    (diagonal_le _ _ _ fun i j he => Nat.le_of_eq (h i j he).symm)

/-- A single large positive weight, p−1 ones, and q copies of −k attain the
    fixed-support lower bound. The construction also works outside its proof range. -/
theorem sparse_pool_attainment (p q k : Nat) (hp : 0 < p) (hk : 0 < k) :
    ∃ xs ys : List Int, xs.length = p ∧ ys.length = q ∧
      (∀ a ∈ xs, 0 < a) ∧ (∀ a ∈ ys, a < 0) ∧ 0 ≤ xs.sum+ys.sum ∧
      countAt k (xs++ys) 0 = binom (p+q-1) (k-1) + binom (p-1) k := by
  let a : Int := (q:Int)*k + (k:Int)*k + 1
  let ones := List.replicate (p-1) (1:Int)
  let negs := List.replicate q (-(k:Int))
  have ha : 0 < a := by
    dsimp [a]
    exact Int.add_pos_of_nonneg_of_pos
      (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (by decide)
  refine ⟨a::ones,negs,by simp [ones]; omega,by simp [negs],?_,?_,?_,?_⟩
  · intro z hz
    simp only [ones,List.mem_cons,List.mem_replicate] at hz
    rcases hz with rfl | ⟨_,rfl⟩ <;> omega
  · intro z hz
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    omega
  · simp [ones,negs,List.sum_replicate_int,a,Int.mul_neg]; grind
  · cases k with
    | zero => omega
    | succ k =>
      rw [List.cons_append,count_step,Int.zero_add,← diagonal_count,← diagonal_count]
      have hgood : diagonal k (fun i j => selectValue (countAt j negs) i ones a) =
          binom (p-1+q) k := by
        rw [← diagonal_binom]
        apply diagonal_eq
        intro i j he
        simp only [ones,negs,select_replicate,countAt_replicate,Int.mul_one,Int.mul_neg]
        have ht := Int.mul_le_mul_of_nonneg_right (show (j:Int) ≤ (k+1:Nat) by omega)
          (show (0:Int) ≤ (k+1:Nat) by omega)
        have hq := Int.mul_nonneg (show (0:Int) ≤ q by omega) (show (0:Int) ≤ (k+1:Nat) by omega)
        have hh : 0 ≤ a + i + -(↑j * ((k+1:Nat):Int)) := by simp only [a,Int.natCast_succ] at ht hq ⊢; omega
        simp only [hh,ite_true]
      have htail : diagonal (k+1) (fun i j => selectValue (countAt j negs) i ones 0) = binom (p-1) (k+1) := by
        rw [← diagonal_last (k+1) (binom (p-1))]
        apply diagonal_eq
        intro i j he
        simp only [ones,negs,select_replicate,countAt_replicate,Int.mul_one,Int.zero_add,Int.mul_neg]
        cases j with
        | zero => simp [binom]
        | succ j =>
          have ht := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (j+1:Nat) by omega)
            (show (0:Int) ≤ (k+1:Nat) by omega)
          have hh : ¬ 0 ≤ (i:Int) + -(↑(j+1) * ((k+1:Nat):Int)) := by simp only [Int.one_mul] at ht; omega
          simp only [hh,ite_false,Nat.succ_ne_zero,Nat.mul_zero]
      rw [hgood,htail,show p+q-1 = p-1+q by omega,Nat.succ_sub_one]

private theorem all_zero {l : List Int} (h : ∀ a ∈ l, a ≤ 0) (hs : 0 ≤ l.sum) :
    ∀ a ∈ l, a = 0 := by
  intro a ha
  have hn := isum_le (l.erase a) id (fun _ => 0) (fun b hb => h b (List.mem_of_mem_erase hb))
  rw [isum_zero] at hn
  have hperm := int_sum_perm (List.perm_cons_erase ha)
  have hh := h a ha
  simp [isum] at hn
  simp at hperm; omega

/-- The sharp fixed-support bound holds whenever the number of strictly positive coordinates times k
    is at most n. There are no restrictions on the relative sizes of the weights. -/
theorem mms_sparse_positive_sharp {n k : Nat} (x : Fin n → Int) (hk : 0 < k) (hkn : k ≤ n)
    (hx : 0 ≤ totalSum x) (hc : ((List.finRange n).countP (fun i => decide (0 < x i)))*k ≤ n) :
    binom (n-1) (k-1) + binom (((List.finRange n).countP (fun i => decide (0 < x i)))-1) k ≤
      nonnegKSubsetCount k x := by
  let l := (List.finRange n).map x
  let pos := fun a : Int => decide (0 < a)
  let xs := l.filter pos
  let ys := l.filter (fun a => !pos a)
  have hp : (xs++ys).Perm l := List.filter_append_perm pos l
  have hl : l.length = n := by simp [l]
  have hlen : xs.length+ys.length = n := by simpa [hl] using hp.length_eq
  have hsum : 0 ≤ xs.sum+ys.sum := by rw [← List.sum_append,int_sum_perm hp]; exact hx
  have hy (a) (ha : a ∈ ys) : a ≤ 0 := by simpa [ys,pos] using (List.mem_filter.mp ha).2
  rw [← count_weights,← countAt_perm hp]
  have hcx : (List.finRange n).countP (fun i => decide (0 < x i)) = xs.length := by
    simp [xs,← List.countP_eq_length_filter,l,List.countP_map,Function.comp_def,pos]
  rw [hcx]
  by_cases hne : 0 < xs.length
  · have hx' (a) (ha : a ∈ xs) : 0 ≤ a := by have := (List.mem_filter.mp ha).2; simp [pos] at this; omega
    have hcount : xs.length*k ≤ n := by
      simpa only [xs,← List.countP_eq_length_filter,l,List.countP_map,Function.comp_def,pos] using hc
    have hcap : xs.length*(k-1) ≤ ys.length := by
      rw [show k=k-1+1 by omega,Nat.mul_succ] at hcount; omega
    simpa only [List.length_append,hlen] using sparse_pool_sharp_bound xs ys hk hne hcap hx' hy hsum
  · have hem : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hb : binom (xs.length-1) k = 0 := binom_gt _ _ (by omega)
    rw [hb,Nat.add_zero]
    simp only [hem,List.nil_append] at hp ⊢
    have hylen : ys.length = n := hp.length_eq.trans hl
    have hnn : 0 ≤ ys.sum := by simpa only [hem,List.sum_nil,Int.zero_add] using hsum
    have hz := all_zero hy hnn
    cases heq : ys with
    | nil => rw [heq] at hylen; simp at hylen; omega
    | cons a r =>
      rw [heq] at hylen hy hnn hz
      have ha := hz a (by simp)
      have h := sparse_pool_bound [a] r hk (by simp) (by simp at hylen ⊢; omega)
        (by simp [ha]) (fun b hb => hy b (by simp [hb])) (by simpa using hnn)
      simpa only [List.singleton_append,hylen] using h

theorem mms_sparse_positive {n k : Nat} (x : Fin n → Int) (hk : 0 < k) (hkn : k ≤ n)
    (hx : 0 ≤ totalSum x) (hc : ((List.finRange n).countP (fun i => decide (0 < x i)))*k ≤ n) :
    binom (n-1) (k-1) ≤ nonnegKSubsetCount k x :=
  Nat.le_trans (Nat.le_add_right _ _) (mms_sparse_positive_sharp x hk hkn hx hc)

/-- The exact minimum with p strictly positive coordinates, stated in the project's
    original Fin n model. The first clause is the lower bound and the second attains it. -/
theorem fixed_positive_minimum {n k p : Nat} (hk : 0 < k) (hp : 0 < p) (hcap : p*k ≤ n) :
    (∀ x : Fin n → Int, 0 ≤ totalSum x →
      (List.finRange n).countP (fun i => decide (0 < x i)) = p →
      binom (n-1) (k-1) + binom (p-1) k ≤ nonnegKSubsetCount k x) ∧
    (∃ x : Fin n → Int, 0 ≤ totalSum x ∧
      (List.finRange n).countP (fun i => decide (0 < x i)) = p ∧
      nonnegKSubsetCount k x = binom (n-1) (k-1) + binom (p-1) k) := by
  have hkn := Nat.mul_le_mul_right k hp
  have hpn := Nat.mul_le_mul_left p hk
  simp only [Nat.one_mul,Nat.mul_one] at hkn hpn
  constructor
  · intro x hx hs
    simpa only [hs] using mms_sparse_positive_sharp x hk (by omega) hx (by rw [hs]; exact hcap)
  · obtain ⟨xs,ys,hx,hy,hpos,hneg,hs,hcount⟩ := sparse_pool_attainment p (n-p) k hp hk
    let ws := xs++ys
    have hlen : ws.length=n := by simp [ws,hx,hy]; omega
    let x : Fin n → Int := fun i => ws.get (i.cast hlen.symm)
    have he : (List.finRange n).map x = ws := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h₁ h₂; simp [x]
    refine ⟨x,?_,?_,?_⟩
    · unfold totalSum; rw [he]; simpa only [ws,List.sum_append] using hs
    · change (List.finRange n).countP ((fun a : Int => decide (0 < a)) ∘ x) = p
      rw [← List.countP_map,he]
      change (xs++ys).countP (fun a => decide (0 < a)) = p
      have heq := List.filter_eq_self.mpr (fun a ha => decide_eq_true (hpos a ha))
      have hn : ys.countP (fun a => decide (0 < a)) = 0 := List.countP_eq_zero.mpr
        (fun a ha => by have := hneg a ha; simp; omega)
      rw [List.countP_append,hn,Nat.add_zero,List.countP_eq_length_filter,heq,hx]
    · rw [← count_weights,he]
      simpa only [show p+(n-p)=n by omega] using hcount

end MMSConjecture
