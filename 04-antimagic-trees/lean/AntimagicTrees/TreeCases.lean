import AntimagicTrees.Eleven

namespace AntimagicTrees

theorem member_child {n} (T : FinTree n) (r w v : Fin n) : v ∈ children T r w ↔ v≠r ∧ parent T r v=w := by
  simp [children,mem_nonroots]

theorem parent_of_root_neighbor {n} (T : FinTree n) (r v : Fin n)
    (rv : r≠v) (adj : T.adj r v=true) : parent T r v=r := by
  rcases adjacent_orientation T r r v adj with ⟨hp,_⟩ | hp
  · simp [parent] at hp; contradiction
  · exact hp.1

theorem rooted_induction {n} (T : FinTree n) (r : Fin n) {P : Fin n → Prop} (hr : P r)
    (step : ∀ w v, P w → v ∈ children T r w → P v) (v) : P v := by
  have h (k w) (eq : depth T r w=k) : P w := by
    induction k using Nat.strongRecOn generalizing w with
    | ind k ih =>
      by_cases wr : w=r
      · exact wr ▸ hr
      · apply step (parent T r w) w (ih _ (by have := (parent_spec T r w wr).2; omega) _ rfl)
        exact (member_child ..).2 ⟨wr,rfl⟩
  exact h _ v rfl

theorem length_bound {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := sub x (by simp)
    have ht : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (show z≠x from fun e => (List.nodup_cons.mp nd).1 (e ▸ hz))).2 (sub z (by simp [hz]))
    have bound := ih (List.nodup_cons.mp nd).2 ht
    rw [List.length_erase_of_mem hx] at bound
    have pos := List.length_pos_of_mem hx
    simp; omega

theorem degree_sum {n} (T : FinTree n) (r : Fin n) :
    ((List.finRange n).map T.deg).sum=2*(n-1) := by
  let c := fun v => (children T r v).length
  have f (xs : List (Fin n)) : (xs.map T.deg).sum=(xs.map c).sum+
      (xs.map fun v => if v=r then 0 else 1).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih => have hv := degree_children T r v; change T.deg v=c v+_ at hv
                      simp only [List.map_cons,List.sum_cons]; omega
  have perm := (List.perm_cons_erase (List.mem_finRange r)).map fun v => if v=r then 0 else 1
  have extra := perm.sum_nat
  have on (v) (h : v ∈ nonroots r) : (if v=r then 0 else 1)=1 := by simp [(mem_nonroots ..).1 h]
  simp only [List.map_cons,List.sum_cons,↓reduceIte,Nat.zero_add] at extra
  change _=(List.map (fun v => if v=r then 0 else 1) (nonroots r)).sum at extra
  rw [List.map_congr_left on,List.map_const',List.sum_replicate_nat] at extra
  simp [nonroots,List.length_erase_of_mem (List.mem_finRange r)] at extra
  have count : ((List.finRange n).map c).sum=n-1 := children_total T r
  have eq := f (List.finRange n)
  omega

theorem named_two {n} (T : FinTree n) (count : T.deg2Count=2) :
    ∃ a b, a≠b ∧ ∀ v, T.deg v=2 ↔ v=a ∨ v=b := by
  let ds := (List.finRange n).filter fun v => T.deg v == 2
  have len : ds.length=2 := count
  obtain ⟨a,b,eq⟩ : ∃ a b, ds=[a,b] := by
    cases h : ds with
    | nil => simp_all
    | cons a tail =>
      cases tail with
      | nil => simp_all
      | cons b tail =>
        have empty : tail=[] := by apply List.length_eq_zero_iff.mp; rw [h] at len
                                   simp only [List.length_cons] at len; omega
        subst tail; exact ⟨a,b,rfl⟩
  have nd : ds.Nodup := (List.nodup_finRange n).filter _
  refine ⟨a,b,by simpa [eq] using nd,fun v => ?_⟩
  have h : v ∈ ds ↔ T.deg v=2 := by simp [ds]
  simpa [eq] using h.symm

theorem branch_for_two {n} (T : FinTree n) (large : 5≤n) (a b : Fin n)
    (ab : a≠b) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b) : ∃ r, 3≤T.deg r := by
  apply Classical.byContradiction
  intro no
  let R := (nonroots a).erase b
  have hb := (mem_nonroots ..).2 (Ne.symm ab)
  have perm : (List.finRange n).Perm (a::b::R) := (List.perm_cons_erase (List.mem_finRange a)).trans
    ((List.perm_cons_erase hb).cons a)
  have nd := perm.nodup (List.nodup_finRange n)
  have dr (v) (hv : v ∈ R) : T.deg v≤1 := by
    have la := (List.nodup_cons.mp nd).1
    have lb := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have d := ds v
    have hi : ¬3≤T.deg v := fun h => no ⟨v,h⟩
    have va : v≠a := fun e => la (List.mem_cons.mpr (.inr (e ▸ hv)))
    have vb : v≠b := fun e => lb (e ▸ hv)
    omega
  have bounded (xs : List (Fin n)) (bound : ∀ v ∈ xs, T.deg v≤1) : (xs.map T.deg).sum≤xs.length := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      have h := bound v (by simp)
      have lim := ih (fun w hw => bound w (by simp [hw]))
      simp; omega
  have sum := (perm.map T.deg).sum_nat
  have llen := perm.length_eq
  have sa := (ds a).2 (.inl rfl)
  have sb := (ds b).2 (.inr rfl)
  simp [sa,sb,degree_sum T a] at sum
  simp at llen
  have := bounded R dr; omega

private theorem one_child_list {α : Type} {xs : List α} (h : xs.length=1) : ∃ v, xs=[v] := by
  cases xs with
  | nil => simp at h
  | cons v tail =>
    have he : tail=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at h; omega
    exact ⟨v,by simp [he]⟩

theorem outer_branch {n} (T : FinTree n) (large : 5≤n) (a b : Fin n) (ab : a≠b)
    (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b) (adj : T.adj a b=true) :
    ∃ r, 3≤T.deg r ∧ (T.adj r a=true ∨ T.adj r b=true) := by
  have da := (ds a).2 (.inl rfl)
  have db := (ds b).2 (.inr rfl)
  have pa := parent_of_root_neighbor T a b ab adj
  have bm := (member_child T a a b).2 ⟨Ne.symm ab,pa⟩
  let C := children T a
  have root : (C a).length=2 := by have := degree_children T a a; simp at this; change (children T a a).length=2; omega
  have lone : (C b).length=1 := by
    have hh := degree_children T a b; simp [Ne.symm ab] at hh
    change (children T a b).length=1; omega
  obtain ⟨y,cy⟩ := one_child_list lone
  have py := (member_child T a b y).1 (by change y ∈ C b; simp [cy])
  have xp : (C a).Perm (b::(C a).erase b) := List.perm_cons_erase bm
  have le : ((C a).erase b).length=1 := by rw [List.length_erase_of_mem bm,root]
  obtain ⟨x,ex⟩ := one_child_list le
  rw [ex] at xp
  have mx := xp.mem_iff.mpr (show x ∈ [b,x] by simp)
  have px := (member_child T a a x).1 mx
  have nodup : (C a).Nodup := ((List.nodup_finRange n).erase a).filter _
  have xb : x≠b := by have h := xp.nodup nodup; simp at h; exact Ne.symm h
  have yb : y≠b := by have h := (parent_spec T a y py.1).2; rw [py.2] at h; intro e; rw [e] at h; omega
  have dx := degree_children T a x
  have dy := degree_children T a y
  simp [px.1] at dx; simp [py.1] at dy
  have hx := ds x; have hy := ds y
  by_cases bx : 3≤T.deg x
  · have h := (parent_spec T a x px.1).1; rw [px.2] at h
    exact ⟨x,bx,.inl (T.symm x a ▸ h)⟩
  by_cases by' : 3≤T.deg y
  · have h := (parent_spec T a y py.1).1; rw [py.2] at h
    exact ⟨y,by',.inr (T.symm y b ▸ h)⟩
  have xempty : C x=[] := List.length_eq_zero_iff.mp (by change (children T a x).length=0; grind)
  have yempty : C y=[] := List.length_eq_zero_iff.mp (by change (children T a y).length=0; grind)
  have subset (v : Fin n) : v ∈ [a,b,x,y] := by
    apply rooted_induction T a (P := fun u => u ∈ [a,b,x,y]) (by simp) _ v
    intro w u hw hu
    change u ∈ C w at hu
    simp at hw; rcases hw with rfl | rfl | rfl | rfl
    · have := xp.mem_iff.mp hu; simp at this ⊢; grind
    · simp [cy] at hu; simp [hu]
    · simp [xempty] at hu
    · simp [yempty] at hu
  have h := length_bound (List.nodup_finRange n) (fun v _ => subset v)
  simp at h; omega

end AntimagicTrees
