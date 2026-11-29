import MMSConjecture.Triples

namespace MMSConjecture.SignCertificate

abbrev Row (n : Nat) := Nat × List (Fin n)

private def dot (xs : List α) (c w : α → Int) := (xs.map (fun i => c i*w i)).sum

private theorem dot_add (xs : List α) (c d w : α → Int) :
    dot xs (fun i => c i+d i) w=dot xs c w+dot xs d w := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih => simp only [dot,List.map_cons,List.sum_cons,Int.add_mul] at *; omega

private theorem dot_scale (xs : List α) (a : Int) (c w : α → Int) :
    dot xs (fun i => a*c i) w=a*dot xs c w := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih => simp only [dot,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc] at *; omega

private theorem single (xs : List (Fin n)) (w : Fin n → Int) (j : Fin n) (nd : xs.Nodup) :
    dot xs (fun i => if i=j then 1 else 0) w = if j∈xs then w j else 0 := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    have h := List.nodup_cons.mp nd
    simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
    by_cases he : i=j
    · subst i; simp [h.1,ih h.2]
    · simp [he,Ne.symm he,ih h.2]

private def incidence (s : List (Fin n)) (i : Fin n) : Int := (s.count i : Int)

private theorem incidence_dot (s : List (Fin n)) (w : Fin n → Int) :
    dot (List.finRange n) (incidence s) w=subsetSum w s := by
  induction s with
  | nil => simp [dot,incidence,subsetSum,List.map_const']
  | cons j s ih =>
    have eq : incidence (j::s) = fun i => (if i=j then (1:Int) else 0)+incidence s i := by
      funext i; by_cases h : i=j <;> simp_all [incidence,Int.add_comm,eq_comm]
    rw [eq,dot_add,single _ _ _ (List.nodup_finRange _),ih]; simp [subsetSum]

private def coeff : List (Row n) → Fin n → Int
  | [], _ => 0
  | (a,s)::rs, i => a*incidence s i+coeff rs i

private def value (w : Fin n → Int) (rs : List (Row n)) := (rs.map (fun (a,s) => (a:Int)*subsetSum w s)).sum

private theorem value_dot (rs : List (Row n)) (w : Fin n → Int) :
    dot (List.finRange n) (coeff rs) w=value w rs := by
  induction rs with
  | nil => simp [dot,coeff,value,List.map_const']
  | cons r rs ih =>
    rcases r with ⟨a,s⟩
    change dot _ (fun i => (a:Int)*incidence s i+coeff rs i) w=_
    rw [dot_add,dot_scale,incidence_dot,ih]; rfl

private def balance (c : α → Int) : List α → Int → Bool
  | [], credit => decide (credit=0)
  | i::xs, credit => decide (0≤credit+c i) && balance c xs (credit+c i)

private theorem balance_sound {c w : α → Int} (xs : List α) (credit z : Int) (hc : 0≤credit)
    (hs : xs.Pairwise (fun i j => w j ≤ w i)) (hz : ∀ i ∈ xs, w i≤z)
    (ok : balance c xs credit) : 0≤credit*z+dot xs c w := by
  induction xs generalizing credit z with
  | nil => simp [balance] at ok; simp [ok,dot]
  | cons i xs ih =>
    simp only [balance,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := List.pairwise_cons.mp hs
    have v := ih _ (w i) ok.1 h.2 h.1 ok.2
    have u := Int.mul_le_mul_of_nonneg_left (hz i (by simp)) hc
    simp only [dot,List.map_cons,List.sum_cons,Int.add_mul] at v ⊢; omega

def dualOK (neg pos : List (Row n)) (baseline : Nat) :=
  balance (fun i => coeff neg i+(-1)*coeff pos i+(-1)*(baseline:Int)) (List.finRange n) 0

theorem dual_contradiction {w : Fin n → Int} (hs : ∀ i j, i≤j → w j≤w i)
    (total : 0≤totalSum w) (neg pos : List (Row n)) (baseline : Nat)
    (hn : ∀ r ∈ neg, subsetSum w r.2<0) (hp : ∀ r ∈ pos, 0≤subsetSum w r.2)
    (strict : neg.any (fun r => decide (0<r.1))=true) (ok : dualOK neg pos baseline) : False := by
  have pw : (List.finRange n).Pairwise (fun i j => w j≤w i) :=
    by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij; apply hs; simp; omega
  cases n with
  | zero => simp [dualOK,balance] at ok; have h : ∀ s : List (Fin 0), subsetSum w s=0 := by
              intro s; cases s with
              | nil => rfl
              | cons i _ => exact i.elim0
            obtain ⟨r,hr,_⟩ := List.any_eq_true.mp strict
            have := hn r hr; rw [h] at this; omega
  | succ n =>
    have nonneg := balance_sound (w:=w) _ 0 (w 0) (by decide) pw (fun i _ => hs _ i (Fin.zero_le _)) ok
    change 0≤0*w 0+dot _ (fun i => coeff neg i+(-1)*coeff pos i+(-1)*(baseline:Int)) w at nonneg
    rw [dot_add,dot_add,dot_scale,value_dot,value_dot] at nonneg
    have base : dot (List.finRange (n+1)) (fun _ => (-1)*(baseline:Int)) w=(-1)*(baseline:Int)*totalSum w := by
      have h := dot_scale (List.finRange (n+1)) ((-1)*(baseline:Int)) (fun _ => 1) w
      simpa [dot,totalSum] using h
    rw [base] at nonneg
    have posSum : 0≤value w pos := by
      clear ok nonneg
      induction pos with
      | nil => simp [value]
      | cons r rs ih =>
        change 0≤(r.1:Int)*subsetSum w r.2+value w rs
        exact Int.add_nonneg (Int.mul_nonneg (by omega) (hp _ (by simp))) (by
          exact ih (fun t h => hp t (by simp [h])))
    have negSum : value w neg<0 := by
      have bound (rs : List (Row (n+1))) (h : ∀ r ∈ rs, subsetSum w r.2<0) :
          value w rs ≤ if rs.any (fun r => decide (0<r.1)) then -1 else 0 := by
        induction rs with
        | nil => simp [value]
        | cons r rs ih =>
          have v := ih (fun t ht => h t (by simp [ht]))
          have u := h r (by simp)
          change (r.1:Int)*subsetSum w r.2+value w rs ≤ _
          cases he : rs.any (fun r => decide (0<r.1))
          all_goals by_cases hpos : 0<r.1
          all_goals first
            | have hh := Int.mul_neg_of_pos_of_neg (show 0<(r.1:Int) by omega) u
              simp [List.any_cons,he,hpos] at *; omega
            | have hh : r.1=0 := by omega
              simp [List.any_cons,he,hh] at *; omega
      have h := bound neg hn; rw [strict] at h; simp only [ite_true] at h; omega
    have := Int.mul_nonneg (show 0≤(baseline:Int) by omega) total
    grind only

end MMSConjecture.SignCertificate

namespace MMSConjecture.SignCertificate

abbrev Box (n : Nat) := List (Fin n)

theorem both {a b : Bool} (ha : a) (hb : b) : (a && b)=true := by simp [ha,hb]

inductive Tree (n : Nat) where
  | split (pivot : Box n) (positive negative : Tree n)
  | leaf (negative positive : List (Row n)) (baseline : Nat)

def Tree.check (k threshold d mask : Nat) (pos neg : List (Box n)) : Tree n → Bool
  | .split s left right => decide (s.length=k+1) &&
      left.check k threshold d (starMask d s ||| mask) (s::pos) neg &&
      right.check k threshold d mask pos (s::neg)
  | .leaf ns ps b => ns.all (fun r => neg.contains r.2 ||
      (decide (r.2.length=k+1) && decide (threshold ≤ nonstarCount r.2+(starMask d r.2 ||| mask)%(2^d-1)))) &&
    ps.all (fun r => pos.contains r.2) && ns.any (fun r => decide (0<r.1)) && dualOK ns ps b

private theorem sound {n k threshold d : Nat} (hd : 0<d) (w : Fin (n+1) → Int)
    (hs : ∀ i j, i≤j → w j≤w i) (ht : 0≤totalSum w)
    (hno : ¬ binom n k≤nonnegKSubsetCount (k+1) w)
    (goal : binom n k≤threshold) (tree : Tree (n+1))
    (pos neg : List (Box (n+1))) (hp : ∀ s ∈ pos, s.length=k+1 ∧ 0≤subsetSum w s)
    (hn : ∀ s ∈ neg, subsetSum w s<0) (ok : tree.check k threshold d (starUnion k d pos) pos neg) : False := by
  induction tree generalizing pos neg with
  | split s l r hl hr =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : 0≤subsetSum w s
    · refine hl (s::pos) neg ?_ hn ?_
      · intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact ⟨ok.1.1,h⟩ | exact hp t hm
      · rw [starUnion_cons d s pos ok.1.1]; exact ok.1.2
    · apply hr pos (s::neg) hp _ ok.2
      intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact Int.lt_of_not_ge h | exact hn t hm
  | leaf ns ps b =>
    simp only [Tree.check,Bool.and_eq_true,List.all_eq_true] at ok
    apply dual_contradiction hs ht ns ps b _ _ ok.1.2 ok.2
    · intro r hr
      have h := ok.1.1.1 r hr
      simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with h|⟨len,cnt⟩
      · exact hn _ h
      · exact star_negative hd hs hno r.2 pos len hp (Nat.le_trans goal cnt)
    · intro r hr; exact hp _ (List.contains_iff_mem.mp (ok.1.1.2 r hr)) |>.2

theorem proves {n k threshold d : Nat} (tree : Tree (n+1)) (hd : 0<d) (goal : binom n k≤threshold)
    (ok : tree.check k threshold d 0 [] []) : MMSHolds (n+1) (k+1) := by
  apply sorted_indices; intro w hs ht; apply Classical.byContradiction; intro hno
  apply sound hd w hs ht hno goal tree [] [] (by simp) (by simp)
  rwa [starUnion_nil]

def Tree.checkAll (k threshold d mask : Nat) (pos neg : List (Box n)) : Tree n → Bool
  | .split s left right => decide (s.length=k+1) &&
      left.checkAll k threshold d (fullMask d s ||| mask) (s::pos) neg &&
      right.checkAll k threshold d mask pos (s::neg)
  | .leaf ns ps b => ns.all (fun r => neg.contains r.2 ||
      (decide (r.2.length=k+1) && decide (threshold ≤ (fullMask d r.2 ||| mask)%(2^d-1)))) &&
    ps.all (fun r => pos.contains r.2) && ns.any (fun r => decide (0<r.1)) && dualOK ns ps b

private theorem soundAll {n k threshold d : Nat} (hd : 0<d) (w : Fin (n+1) → Int)
    (hs : ∀ i j, i≤j → w j≤w i) (ht : 0≤totalSum w)
    (hno : ¬ binom n k≤nonnegKSubsetCount (k+1) w)
    (goal : binom n k≤threshold) (tree : Tree (n+1))
    (pos neg : List (Box (n+1))) (hp : ∀ s ∈ pos, s.length=k+1 ∧ 0≤subsetSum w s)
    (hn : ∀ s ∈ neg, subsetSum w s<0) (ok : tree.checkAll k threshold d (fullUnion d pos) pos neg) : False := by
  induction tree generalizing pos neg with
  | split s l r hl hr =>
    simp only [Tree.checkAll,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : 0≤subsetSum w s
    · refine hl (s::pos) neg ?_ hn ?_
      · intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact ⟨ok.1.1,h⟩ | exact hp t hm
      · exact ok.1.2
    · apply hr pos (s::neg) hp _ ok.2
      intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact Int.lt_of_not_ge h | exact hn t hm
  | leaf ns ps b =>
    simp only [Tree.checkAll,Bool.and_eq_true,List.all_eq_true] at ok
    apply dual_contradiction hs ht ns ps b _ _ ok.1.2 ok.2
    · intro r hr
      have h := ok.1.1.1 r hr
      simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with h|⟨len,cnt⟩
      · exact hn _ h
      · refine full_negative hd hs ?_ r.2 pos len hp ?_
        · simpa using hno
        · simpa using Nat.le_trans goal cnt
    · intro r hr; exact hp _ (List.contains_iff_mem.mp (ok.1.1.2 r hr)) |>.2

theorem provesAll {n k threshold d : Nat} (tree : Tree (n+1)) (hd : 0<d) (goal : binom n k≤threshold)
    (ok : tree.checkAll k threshold d 0 [] []) : MMSHolds (n+1) (k+1) := by
  apply sorted_indices; intro w hs ht; apply Classical.byContradiction; intro hno
  apply soundAll hd w hs ht hno goal tree [] [] (by simp) (by simp)
  exact ok

end MMSConjecture.SignCertificate
