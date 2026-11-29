import MMSConjecture.Averaging

namespace MMSConjecture

-- All vertices in one block have the same label.
private def slots (k : Nat) : Nat → List Nat
  | 0 => []
  | q+1 => slots k q ++ List.replicate k q

private theorem slots_length (k q : Nat) : (slots k q).length = q*k := by
  induction q <;> simp_all [slots,Nat.succ_mul]

private theorem slots_lt {a k q : Nat} (h : a ∈ slots k q) : a < q := by
  induction q with
  | zero => simp [slots] at h
  | succ q ih =>
    simp only [slots,List.mem_append,List.mem_replicate] at h
    rcases h with h | ⟨_,h⟩
    · exact Nat.lt_succ_of_lt (ih h)
    · omega

private theorem slots_uniform (a k q : Nat) : (slots k q).countP (· == a) =
    if a < q then k else 0 := by
  induction q with
  | zero => simp [slots]
  | succ q ih =>
    simp only [slots,List.countP_append,ih,List.countP_replicate]
    by_cases he : a = q
    · subst a; simp
    · have hne := Ne.symm he
      by_cases h : a < q <;> simp [h,hne,show (a < q+1) ↔ a < q by omega]

private def group (s : List (Nat × Int)) (j : Nat) : Int :=
  (s.map (fun z => if z.1 == j then z.2 else 0)).sum

private theorem sum_add (l : List α) (f g : α → Int) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem label_sum (a q : Nat) (v : Int) :
    ((List.range q).map (fun j => if a == j then v else 0)).sum = if a < q then v else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    by_cases he : a = q
    · subst a; simp
    · simp [he,show (a < q+1) ↔ a < q by omega]

private theorem group_total (s : List (Nat × Int)) (q : Nat)
    (h : ∀ z ∈ s, z.1 < q) : ((List.range q).map (group s)).sum = (s.map Prod.snd).sum := by
  induction s with
  | nil =>
    change ((List.range q).map (fun _ => (0:Int))).sum = 0
    induction q <;> simp_all [List.range_succ]
  | cons z s ih =>
    have hlt := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    change ((List.range q).map (fun j => (if z.1 == j then z.2 else 0) + group s j)).sum =
      z.2 + (s.map Prod.snd).sum
    simp only [sum_add,label_sum,hlt,ite_true,ht]

private theorem sum_neg (l : List Int) (hne : l ≠ []) (h : ∀ a ∈ l, a < 0) : l.sum < 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := h a (by simp)
    by_cases he : l = []
    · subst l; simpa
    · have ht := ih he (fun b hb => h b (by simp [hb]))
      simp; omega

/-- Positive multiples of the subset size satisfy MMS, including the full boundary n = 4k. -/
theorem mms_of_dvd {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hdiv : k ∣ n) : MMSHolds n k := by
  obtain ⟨q,rfl⟩ := hdiv
  have hq : 0 < q := by cases q <;> simp_all
  let edges := (List.range q).map (fun j (a : Nat) => a == j)
  have hlen : edges.length = q := by simp [edges]
  apply mms_of_uniform_incidence (slots k q) edges (k*q) k 1
  · rw [slots_length,Nat.mul_comm]
  · exact hk
  · simpa using Nat.mul_le_mul_left k hq
  · decide
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simp only [slots_uniform,List.mem_range.mp ha,ite_true]
  · rw [hlen,Nat.mul_one,Nat.mul_comm]
  · intro s hs hw
    have ht := group_total s q (fun z hz =>
      slots_lt (hs.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)))
    by_cases hex : ∃ j ∈ List.range q, 0 ≤ group s j
    · obtain ⟨j,hj,hg⟩ := hex
      apply List.length_pos_iff.mpr
      intro hem
      have hm : (fun a => a == j) ∈ edges := List.mem_map.mpr ⟨j,hj,rfl⟩
      have hm' : (fun a => a == j) ∈ edges.filter (fun e => decide (0 ≤ (s.map (fun z => if e z.1 then z.2 else 0)).sum)) := List.mem_filter.mpr (And.intro hm (show decide (0 ≤ group s j) = true from decide_eq_true hg))
      rw [hem] at hm'
      contradiction
    · have hnegative := sum_neg ((List.range q).map (group s)) (by
          intro hem
          have he := congrArg List.length hem
          simp at he; omega) (by
          intro a ha
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
          have h : ¬ 0 ≤ group s j := fun h => hex ⟨j,hj,h⟩
          omega)
      omega

theorem mms_four_mul (k : Nat) (hk : 0 < k) : MMSHolds (4*k) k :=
  mms_of_dvd (Nat.mul_pos (by decide) hk) hk ⟨4,Nat.mul_comm _ _⟩

theorem mms_one {n : Nat} (hn : 0 < n) : MMSHolds n 1 :=
  mms_of_dvd hn (by decide) (Nat.one_dvd _)

theorem not_mms_zero_one : ¬ MMSHolds 0 1 := by
  intro h
  have := h (fun _ => 0) (by decide)
  contradiction

private theorem sublist_spec {xs s : List α} {k : Nat} (h : s ∈ sublistsOfLen k xs) :
    s.Sublist xs ∧ s.length=k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons a xs ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      rcases List.mem_append.mp h with hl|hr
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
        have hh := ih ht; exact ⟨hh.1.cons_cons _,by simp [hh.2]⟩
      · have hh := ih hr; exact ⟨hh.1.cons _,hh.2⟩

private theorem labels_uniform (width n : Nat) (s : List Nat) (nd : s.Nodup)
    (bound : ∀ a ∈ s, a<n) : (slots width n).countP s.contains=width*s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h := List.nodup_cons.mp nd
    have tail := ih h.2 (fun t ht => bound t (by simp [ht]))
    have sep (xs : List Nat) :
        xs.countP (a::s).contains = xs.countP (· == a)+xs.countP s.contains := by
      induction xs with
      | nil => rfl
      | cons x xs hi =>
        by_cases he : x=a
        · subst x; simp [h.1,hi]; omega
        · by_cases hs : x∈s <;> simp [he,hs,hi] <;> omega
    rw [sep,slots_uniform,ite_eq_left (bound a (by simp)),tail,List.length_cons,Nat.mul_succ]; omega

private theorem labels_weight (rows : List (Nat × Int)) (s : List Nat) (nd : s.Nodup) :
    (rows.map (fun z => if s.contains z.1 then z.2 else 0)).sum=(s.map (group rows)).sum := by
  induction s with
  | nil => simp [List.map_const']
  | cons a s ih =>
    have h := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,←ih h.2,group,←sum_add]
    congr 1; apply List.map_congr_left
    intro z _
    by_cases he : z.1=a
    · simp [he,h.1]
    · by_cases hs : z.1∈s <;> simp [he,hs]

/-- Averaging over assignments to equal-sized groups transfers an MMS instance
to the unions of the same number of groups. -/
theorem grouped_mms {n k width : Nat} (hw : 0<width) (hk : 0<k) (hkn : k≤n)
    (degree : 0<binom (n-1) (k-1)) (ratio : k*binom n k=n*binom (n-1) (k-1))
    (base : MMSHolds n k) : MMSHolds (width*n) (width*k) := by
  let subsets := sublistsOfLen k (List.finRange n)
  let labels := fun s : List (Fin n) => s.map Fin.val
  let edges := subsets.map (fun s => (labels s).contains)
  have info (s : List (Fin n)) (hs : s∈subsets) : (labels s).Nodup ∧ (labels s).length=k := by
    have sub := sublist_spec hs
    constructor
    · change (s.map Fin.val).Nodup
      rw [List.Nodup,List.pairwise_map]
      exact (sub.1.nodup (List.nodup_finRange n)).imp (fun h he => h (Fin.ext he))
    · simp [labels,sub.2]
  apply mms_of_uniform_incidence (slots width n) edges _ _ _ (by simp [slots_length,Nat.mul_comm])
    (Nat.mul_pos hw hk) (Nat.mul_le_mul_left width hkn) degree
  · intro e he; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
    rw [labels_uniform _ _ _ (info s hs).1 (by
      intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact i.isLt),(info s hs).2]
  · simp only [edges,subsets,List.length_map,kSubsets_length]
    have h := congrArg (width*·) ratio
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  · intro rows hperm hsum
    let w := fun i : Fin n => group rows i.val
    have vals : (List.finRange n).map Fin.val=List.range n := by apply List.ext_getElem <;> simp
    have total : 0≤totalSum w := by
      have h := group_total rows n (fun z hz => slots_lt (hperm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)))
      change 0≤((List.finRange n).map (fun i => group rows i.val)).sum
      rw [←vals,List.map_map] at h; rw [←h] at hsum; exact hsum
    have localBound := base w total
    rw [←List.countP_eq_length_filter,List.countP_map]
    change _ ≤ subsets.countP _
    unfold nonnegKSubsetCount at localBound; rw [←List.countP_eq_length_filter] at localBound
    apply Nat.le_trans localBound
    apply List.countP_mono_left; intro s hs h
    have eq := labels_weight rows (labels s) (info s hs).1
    change decide (0≤(rows.map (fun z => if (labels s).contains z.1 then z.2 else 0)).sum)=true
    rw [eq]; apply decide_eq_true
    change decide (0≤subsetSum w s)=true at h
    simpa [labels,w,subsetSum,List.map_map,Function.comp_def] using (of_decide_eq_true h)

end MMSConjecture
