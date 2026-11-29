import MMSConjecture.GroupScheme

namespace MMSConjecture.GroupScheme

abbrev Row (m u : Nat) := Nat × Box m u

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

private def coeff : List (SignCertificate.Row n) → Fin n → Int
  | [], _ => 0
  | (a,s)::rs, i => a*incidence s i+coeff rs i

private def value (w : Fin n → Int) (rs : List (SignCertificate.Row n)) := (rs.map (fun (a,s) => (a:Int)*subsetSum w s)).sum

private theorem value_dot (rs : List (SignCertificate.Row n)) (w : Fin n → Int) :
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


private def column {n : Nat} (neg pos : List (SignCertificate.Row n)) (baseline : Nat) (i : Fin n) :=
  coeff neg i + (-1)*coeff pos i + (-1)*(baseline:Int)

private def blockOK {n : Nat} (neg pos : List (SignCertificate.Row n)) (base : Nat) :=
  balance (column neg pos base) (List.finRange n) 0

private theorem block_bound {n : Nat} (w : Fin (n+1) → Int) (order : Descending w)
    (neg pos : List (SignCertificate.Row (n+1))) (base : Nat) (ok : blockOK neg pos base) :
    (base:Int)*totalSum w ≤ value w neg-value w pos := by
  have sorted : (List.finRange (n+1)).Pairwise (fun i j => w j≤w i) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij; apply order; simp; omega
  have h := balance_sound (w:=w) _ 0 (w 0) (by decide) sorted (fun i _ => order _ i (Fin.zero_le _)) ok
  change 0≤0*w 0+dot _ (fun i => coeff neg i+(-1)*coeff pos i+(-1)*(base:Int)) w at h
  rw [dot_add,dot_add,dot_scale,value_dot,value_dot] at h
  have c : dot (List.finRange (n+1)) (fun _ => (-1)*(base:Int)) w=(-1)*(base:Int)*totalSum w := by
    have e := dot_scale (List.finRange (n+1)) ((-1)*(base:Int)) (fun _ => 1) w
    simpa [dot,totalSum] using e
  rw [c] at h; simp at h; rw [Int.neg_mul] at h; omega

private theorem block_bound_positive {n : Nat} (hn : 0<n) (w : Fin n → Int) (order : Descending w)
    (neg pos : List (SignCertificate.Row n)) (base : Nat) (ok : blockOK neg pos base) :
    (base:Int)*totalSum w ≤ value w neg-value w pos := by
  cases n with
  | zero => omega
  | succ n => exact block_bound w order neg pos base ok

private def project {n m u : Nat} (get : Box m u → List (Fin n)) (rs : List (Row m u)) : List (SignCertificate.Row n) :=
  rs.map (fun r => (r.1,get r.2))

def dual {m u : Nat} (ns ps : List (Row m u)) (base : Nat) := ns.any (fun r => decide (0<r.1)) &&
  blockOK (project Prod.fst ns) (project Prod.fst ps) base &&
  blockOK (project Prod.snd ns) (project Prod.snd ps) base

private def mass {m u : Nat} (a : Fin m → Int) (b : Fin u → Int) (rs : List (Row m u)) :=
  (rs.map (fun r => (r.1:Int)*weight a b r.2)).sum

private theorem mass_project {m u : Nat} (a : Fin m → Int) (b : Fin u → Int) (rs : List (Row m u)) :
    mass a b rs=value a (project Prod.fst rs)+value b (project Prod.snd rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (r.1:Int)*weight a b r.2+mass a b rs=
      (r.1:Int)*subsetSum a r.2.1+value a (project Prod.fst rs)+
      ((r.1:Int)*subsetSum b r.2.2+value b (project Prod.snd rs))
    rw [ih,weight,Int.mul_add]; omega

private theorem positive_mass {m u : Nat} (a : Fin m → Int) (b : Fin u → Int) (rs : List (Row m u))
    (h : ∀ r∈rs, 0≤weight a b r.2) : 0≤mass a b rs := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    change 0≤(r.1:Int)*weight a b r.2+mass a b rs
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (h _ (by simp))) (ih (fun t ht => h t (by simp [ht])))

private theorem negative_mass {m u : Nat} (a : Fin m → Int) (b : Fin u → Int) (rs : List (Row m u))
    (h : ∀ r∈rs, weight a b r.2<0) :
    mass a b rs≤if rs.any (fun r => decide (0<r.1)) then -1 else 0 := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    have lower := ih (fun t ht => h t (by simp [ht]))
    have self := h r (by simp)
    change (r.1:Int)*weight a b r.2+mass a b rs≤_
    by_cases z : r.1=0
    · rw [List.any_cons,show decide (0<r.1)=false by simp [z],Bool.false_or]
      simpa [z] using lower
    · have pos : 0<r.1 := by omega
      have term := Int.mul_neg_of_pos_of_neg (show 0<(r.1:Int) by omega) self
      cases test : rs.any (fun r => decide (0<r.1)) <;> simp [test,List.any_cons,pos] at * <;> omega

theorem dual_false (d : Design) (hyp : Admissible d) {a : Fin d.pairs → Int} {b : Fin d.singles → Int} (ha : Descending a) (hb : Descending b)
    (ht : 0≤totalSum a+totalSum b) (ns ps : List (Row d.pairs d.singles)) (base : Nat)
    (hn : ∀ r∈ns, weight a b r.2<0) (hp : ∀ r∈ps, 0≤weight a b r.2)
    (ok : dual ns ps base) : False := by
  simp only [dual,Bool.and_eq_true] at ok
  have h₁ := block_bound_positive hyp.pairs_pos a ha _ _ base ok.1.2
  have h₂ := block_bound_positive hyp.singles_pos b hb _ _ base ok.2
  have positive := positive_mass a b ps hp
  have negative := negative_mass a b ns hn
  rw [ok.1.1] at negative
  rw [mass_project] at positive negative
  have total := Int.mul_nonneg (show 0≤(base:Int) by omega) ht
  rw [Int.mul_add] at total
  simp only [ite_true] at negative; omega

end MMSConjecture.GroupScheme
