import TreePacking.Catalog

namespace TreePacking.Paths

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem addTotal (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

private theorem totalConst (xs : List α) (v : Nat) : total xs (fun _ => v) = xs.length * v := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, Nat.succ_mul] at *; omega

private theorem totalMono (xs : List α) {f g : α → Nat} (le : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp [total] at *; have := le x; omega

private theorem swapTotal (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [totalConst,Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun y => f x y + total xs (fun i => f i y))
    rw [ih,addTotal]

private theorem filterTotal (xs : List α) (p : α → Bool) :
    (xs.filter p).length = total xs (fun x => (p x).toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter, total, h] at * <;> omega

private def upper {n} (g : FinGraph n) (a b : Fin n) :=
  (decide (a.val < b.val) && g.adj a b).toNat

private theorem edgeSum {n} (g : FinGraph n) :
    g.edgeCount = total (List.finRange n) (fun a => total (List.finRange n) (upper g a)) := by
  unfold FinGraph.edgeCount
  generalize List.finRange n = l
  suffices ∀ (xs : List (Fin n)) (acc : Nat), xs.foldl (fun a u => a +
      (l.filter (fun v => decide (u.val < v.val) && g.adj u v)).length) acc =
      acc + total xs (fun u => total l (upper g u)) by simpa using this l 0
  intro xs
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons,ih,filterTotal]
    simp [total,Nat.add_assoc]
    rfl

private theorem handshake {n} (g : FinGraph n) :
    total (List.finRange n) g.degree = g.edgeCount + g.edgeCount := by
  let l := List.finRange n
  have row (x : Fin n) : g.degree x =
      total l (upper g x) + total l (fun y => upper g y x) := by
    rw [← addTotal]
    unfold FinGraph.degree
    rw [filterTotal]
    apply congrArg (total l)
    funext y
    by_cases h : x.val < y.val
    · have hn : ¬ y.val < x.val := by omega
      simp [upper,h,hn]
    by_cases h' : y.val < x.val
    · simp [upper,h,h',g.symm x y]
    have eq : x = y := Fin.ext (by omega)
    subst y; simp [upper,g.loopless]
  change total l g.degree = _
  rw [show g.degree = _ from funext row,addTotal,← swapTotal l l (upper g),edgeSum]

theorem degreePositive {n} {g : FinGraph n} (ht : g.IsTree) (hn : 1 < n) (v : Fin n) :
    0 < g.degree v := by
  let w : Fin n := if v.val = 0 then ⟨1,hn⟩ else ⟨0,by omega⟩
  have ne : v ≠ w := by intro eq; have e := congrArg Fin.val eq; unfold w at e; split at e <;> simp_all
  have first {a b} (r : g.Reach a b) (diff : a ≠ b) : ∃ x, g.adj a x = true := by
    cases r with
    | refl => contradiction
    | step e _ => exact ⟨_,e⟩
  obtain ⟨x,e⟩ := first (ht.1 v w) ne
  unfold FinGraph.degree
  rw [← List.countP_eq_length_filter,List.countP_pos_iff]
  exact ⟨x,List.mem_finRange _,e⟩

private theorem singleWeight {n} (v : Fin n) :
    total (List.finRange n) (fun x => (x == v).toNat) = 1 := by
  rw [← filterTotal]
  have nodup : ((List.finRange n).filter (fun x => x == v)).Nodup := (List.nodup_finRange n).filter (fun x => x == v)
  have mem : v ∈ (List.finRange n).filter (fun x => x == v) := by simp [List.mem_finRange]
  apply Nat.le_antisymm
  · have := nodup.length_le_of_subset (l₂ := [v]) (by intro x hx; simpa using (List.mem_filter.mp hx).2)
    simpa using this
  · exact List.length_pos_of_mem mem

theorem existsLeaf {n} {g : FinGraph n} (tree : g.IsTree) (hn : 1 < n) : ∃ v, g.degree v = 1 := by
  let l := List.finRange n
  have deg := handshake g
  have budget := tree.2
  apply Classical.byContradiction
  intro h
  have lower (v : Fin n) : 2 ≤ g.degree v := by
    have := degreePositive tree hn v; have h' : g.degree v ≠ 1 := fun e => h ⟨v,e⟩; omega
  have lt := totalMono l lower
  rw [totalConst,List.length_finRange] at lt
  change total (List.finRange n) g.degree = _ at deg
  dsimp [l] at lt
  omega

private theorem degrees {n} {g : FinGraph n} (tree : g.IsTree) (hn : 1 < n)
    (leaves : g.leafCount ≤ 2) : (∃ v, g.degree v = 1) ∧ g.MaxDegAtMost 2 := by
  let l := List.finRange n
  let leaf (v : Fin n) := (g.degree v == 1).toNat
  have count : total l leaf = g.leafCount := (filterTotal _ _).symm
  have deg := handshake g
  have budget := tree.2
  constructor
  · exact existsLeaf tree hn
  · intro v
    apply Nat.le_of_not_gt
    intro high
    have lower (x : Fin n) : 2 + (x == v).toNat ≤ g.degree x + leaf x := by
      have pos := degreePositive tree hn x
      by_cases eq : x = v
      · subst x; simp [leaf]; omega
      have neq : (x == v) = false := beq_eq_false_iff_ne.mpr eq
      by_cases one : g.degree x = 1
      · simp [leaf,one,neq]
      · have n1 : (g.degree x == 1) = false := beq_eq_false_iff_ne.mpr one
        simp [leaf,neq,n1]; omega
    have le := totalMono l lower
    rw [addTotal,addTotal,totalConst,singleWeight,count] at le
    dsimp [l] at le
    rw [List.length_finRange,deg] at le
    omega

private theorem neighborBound {n} {g : FinGraph n} {v : Fin n} {xs : List (Fin n)}
    (d : xs.Nodup) (h : ∀ x ∈ xs, g.adj v x = true) : xs.length ≤ g.degree v :=
  d.length_le_of_subset (fun a ha => List.mem_filter.mpr ⟨List.mem_finRange a,h a ha⟩)

private structure Chain {n} (g : FinGraph n) (root : Fin n) (k : Nat) where
  f : Nat → Fin n
  start : f 0 = root
  inj : ∀ i, i < k → ∀ j, j < k → f i = f j → i = j
  step : ∀ i, i+1 < k → g.adj (f i) (f (i+1)) = true

private theorem interior {n k g root} (c : @Chain n g root k) (leaf : g.degree root = 1)
    (deg : g.MaxDegAtMost 2) (i : Nat) (hi : i+1 < k) (v : Fin n) (e : g.adj (c.f i) v = true) :
    ∃ j, j < k ∧ (j+1=i ∨ i+1=j) ∧ c.f j = v := by
  by_cases plus : c.f (i+1) = v
  · exact ⟨_,hi,Or.inr rfl,plus⟩
  cases i with
  | zero =>
    have he := c.step 0 hi
    have b := neighborBound (xs := [c.f 1,v]) (by simp [plus]) (v := c.f 0)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    simp [c.start,leaf] at b
  | succ i =>
    by_cases minus : c.f i = v
    · exact ⟨_,by omega,Or.inl rfl,minus⟩
    have different : c.f i ≠ c.f (i+1+1) := by intro h; have := c.inj i (by omega) _ hi h; omega
    have he := c.step (i+1) hi
    have back : g.adj (c.f (i+1)) (c.f i) = true := by rw [g.symm]; exact c.step i (by omega)
    have b := neighborBound (xs := [c.f i,c.f (i+1+1),v]) (by simp [different,minus,plus]) (v := c.f (i+1))
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    have := deg (c.f (i+1)); simp at b; omega

private theorem chainExists {n} {g : FinGraph n} (conn : g.IsConnected) (root : Fin n)
    (leaf : g.degree root = 1) (deg : g.MaxDegAtMost 2) (k : Nat) (pos : 0 < k) (le : k ≤ n) :
    Nonempty (Chain g root k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      exact ⟨⟨fun _ => root,rfl,by intros; omega,by intros; omega⟩⟩
    obtain ⟨c⟩ := ih (by omega) (by omega)
    let s := (List.range k).map c.f
    have unseen : ∃ v : Fin n, v ∉ s := by
      apply Classical.byContradiction
      intro h
      have d := (List.nodup_finRange n).length_le_of_subset (l₂ := s)
        (by intro a _; exact Classical.byContradiction (fun ha => h ⟨a,ha⟩))
      simp [s] at d; omega
    obtain ⟨y,hy⟩ := unseen
    have m0 : c.f 0 ∈ s := List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨u,hu,v,hv,e⟩ := Catalog.crossing conn s _ _ m0 hy
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hu
    have hi := List.mem_range.mp mi
    have last : i+1 = k := by
      by_cases h : i+1 < k
      · obtain ⟨j,hj,_,eq⟩ := interior c leaf deg i h v e
        exact False.elim (hv (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,eq⟩))
      omega
    let f (a : Nat) := if a=k then v else c.f a
    refine ⟨⟨f,by simp [f,Ne.symm zero,c.start],?_,?_⟩⟩
    · intro a ha b hb eq
      by_cases h : a=k <;> by_cases h' : b=k
      · omega
      · simp only [f,h,h',ite_true,ite_false] at eq
        exact False.elim (hv (List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),eq.symm⟩))
      · simp only [f,h,h',ite_true,ite_false] at eq
        exact False.elim (hv (List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),eq⟩))
      · exact c.inj _ (by omega) _ (by omega) (by simpa [f,h,h'] using eq)
    · intro a ha
      have h : a ≠ k := by omega
      by_cases fin : a+1=k
      · have eq : a=i := by omega
        simp only [f,h,fin,ite_false,ite_true]
        simpa only [eq] using e
      · simpa [f,h,fin] using c.step a (by omega)

theorem pathOrder {n} {g : FinGraph n} (tree : g.IsTree) (leaves : g.leafCount ≤ 2) :
    ∃ f : Fin n → Nat, (∀ u, f u < n) ∧ (∀ u v, f u = f v → u=v) ∧
      ∀ u v, g.adj u v = true → f u + 1 = f v ∨ f v + 1 = f u := by
  classical
  by_cases small : n ≤ 1
  · refine ⟨Fin.val,fun u => u.isLt,fun _ _ => Fin.ext,?_⟩
    intro u v e
    have eq : u=v := Fin.ext (by omega)
    subst v; rw [g.loopless] at e; contradiction
  obtain ⟨⟨root,hl⟩,hd⟩ := degrees tree (by omega) leaves
  obtain ⟨c⟩ := chainExists tree.1 root hl hd n (by omega) (by omega)
  let s := (List.range n).map c.f
  have d : s.Nodup := List.pairwise_map.mpr (List.nodup_range.imp_of_mem
    (fun a b ne eq => ne (c.inj _ (List.mem_range.mp a) _ (List.mem_range.mp b) eq)))
  have all (v : Fin n) : v ∈ s := Catalog.cover d (t := List.finRange n)
    (by intro x _; exact List.mem_finRange _) (by simp [s]) (List.mem_finRange v)
  have existsIdx (v : Fin n) : ∃ i, i < n ∧ c.f i = v := by
    obtain ⟨i,mi,eq⟩ := List.mem_map.mp (all v)
    exact ⟨i,List.mem_range.mp mi,eq⟩
  let f v := (existsIdx v).choose
  have spec v : f v < n ∧ c.f (f v) = v := (existsIdx v).choose_spec
  refine ⟨f,fun u => (spec u).1,fun u v h => (spec u).2.symm.trans ((congrArg c.f h).trans (spec v).2),?_⟩
  have fromInterior u v (hu : f u + 1 < n) (e : g.adj u v = true) :
      f u + 1 = f v ∨ f v + 1 = f u := by
    obtain ⟨j,hj,h,e'⟩ := interior c hl hd _ hu v (by simpa [(spec u).2] using e)
    have eq := c.inj j hj (f v) (spec v).1 (e'.trans (spec v).2.symm)
    omega
  intro u v e
  by_cases h : f u + 1 < n
  · exact fromInterior u v h e
  by_cases h' : f v + 1 < n
  · exact (fromInterior v u h' (by rwa [g.symm])).symm
  have eq : f u = f v := by have := (spec u).1; have := (spec v).1; omega
  have same := (spec u).2.symm.trans ((congrArg c.f eq).trans (spec v).2)
  subst v; rw [g.loopless] at e; contradiction

def zig (k x : Nat) := if x%2 = 0 then x/2 else k-1-x/2

theorem zigBound {k x} (hx : x < k) : zig k x < k := by
  unfold zig; split <;> omega

theorem zigInj {k x y} (hx : x < k) (hy : y < k) (e : zig k x = zig k y) : x=y := by
  unfold zig at e
  split at e <;> split at e <;> omega

theorem zigSum {k x} (hx : x+1 < k) :
    k-1 ≤ zig k x + zig k (x+1) ∧ zig k x + zig k (x+1) ≤ k := by
  unfold zig; split <;> split <;> omega

private def position (n k x : Nat) :=
  if (n-k)%2 = 0 then n-k+zig k x else k-1-zig k x

private theorem sumBand {n k x y} (hk : k ≤ n) (hx : x < k) (hy : y < k)
    (edge : x+1=y ∨ y+1=x) :
    let s := position n k x + position n k y
    if (n-k)%2 = 0 then 2*n-k-1 ≤ s ∧ s ≤ 2*n-k else k-2 ≤ s ∧ s ≤ k-1 := by
  have bound : k-1 ≤ zig k x + zig k y ∧ zig k x + zig k y ≤ k := by
    rcases edge with rfl | rfl
    · exact zigSum hy
    · rw [Nat.add_comm]; exact zigSum hx
  have := zigBound hx; have := zigBound hy
  unfold position
  split <;> simp_all <;> omega

theorem maxLeavesTwo : Target_TPC_MaxLeaves 2 := by
  classical
  intro n T ht
  have order (i : Fin n) := pathOrder (ht i).1 (ht i).2
  let label i := (order i).choose
  have spec (i : Fin n) := (order i).choose_spec
  let f (i : Fin n) (u : Fin (i.val+1)) : Fin n :=
    ⟨position n (i.val+1) (label i u),by
      have hx := zigBound ((spec i).1 u)
      change zig (i.val+1) (label i u) < _ at hx
      unfold position; split <;> omega⟩
  refine ⟨f,?_,?_⟩
  · intro i u v h
    apply (spec i).2.1
    have eq := congrArg Fin.val h
    change position n (i.val+1) (label i u) = position n (i.val+1) (label i v) at eq
    apply zigInj ((spec i).1 u) ((spec i).1 v)
    have bu := zigBound ((spec i).1 u); have bv := zigBound ((spec i).1 v)
    change zig _ (label i u) < _ at bu; change zig _ (label i v) < _ at bv
    change zig (i.val+1) (label i u) = zig (i.val+1) (label i v)
    unfold position at eq
    by_cases even : (n-(i.val+1))%2=0 <;> simp only [even,ite_true,ite_false] at eq <;> omega
  · intro i j u v x y ne e d clash
    have a := sumBand (n:=n) (by have := i.isLt; omega : i.val+1 ≤ n)
      ((spec i).1 u) ((spec i).1 v) ((spec i).2.2 u v e)
    have b := sumBand (n:=n) (by have := j.isLt; omega : j.val+1 ≤ n)
      ((spec j).1 x) ((spec j).1 y) ((spec j).2.2 x y d)
    have eq : (f i u).val + (f i v).val = (f j x).val + (f j y).val := by
      rcases clash with ⟨h,t⟩ | ⟨h,t⟩ <;> rw [h,t] <;> omega
    change position _ _ (label i u) + position _ _ (label i v) =
      position _ _ (label j x) + position _ _ (label j y) at eq
    change (if _ then _ else _) at a b
    dsimp only [label] at eq
    apply ne; apply Fin.ext
    split at a <;> split at b <;> omega

end TreePacking.Paths
