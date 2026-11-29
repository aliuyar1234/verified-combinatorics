import AntimagicTrees.DeleteLeaf
import AntimagicTrees.OddTargets
import AntimagicTrees.EvenUnary

namespace AntimagicTrees

theorem branch_at_most_two {n} (T : FinTree n) (large : 5≤n) (bound : T.deg2Count≤2) :
    ∃ r, 3≤T.deg r := by
  apply Classical.byContradiction
  intro no
  have le (v) : T.deg v≤2 := by have h : ¬3≤T.deg v := fun hr => no ⟨v,hr⟩; omega
  have cap (xs : List (Fin n)) : (xs.map T.deg).sum≤xs.length+(xs.filter fun v => T.deg v==2).length := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      have := le v
      by_cases eq : T.deg v=2 <;> simp [eq] <;> omega
  have sum := cap (List.finRange n)
  rw [degree_sum T ⟨0,by omega⟩,List.length_finRange] at sum
  change 2*(n-1)≤n+T.deg2Count at sum
  omega

private theorem sum_indicator {n} (a : Fin n) (k : Nat) :
    ((List.finRange n).map fun v => if v=a then k else 0).sum=k := by
  have perm := (List.perm_cons_erase (List.mem_finRange a)).map fun v => if v=a then k else 0
  have cons := perm.sum_nat
  have zero (v) (h : v ∈ nonroots a) : (if v=a then k else 0)=0 := by simp [(mem_nonroots ..).1 h]
  simp only [List.map_cons,List.sum_cons,↓reduceIte] at cons
  change _=k+((nonroots a).map (fun v => if v=a then k else 0)).sum at cons
  simpa [List.map_congr_left zero,List.map_const',List.sum_replicate_nat] using cons

/-- At a root of degree at least three the tree has a leaf outside any two named vertices. -/
theorem third_leaf {n} (T : FinTree n) (r x y : Fin n) (high : 3≤T.deg r) :
    ∃ l, l≠r ∧ l≠x ∧ l≠y ∧ T.deg l=1 := by
  apply Classical.byContradiction
  intro no
  let C := fun v => (children T r v).length
  have root := degree_children T r r
  simp at root
  have lower (v) : 1+(if v=r then 2 else 0) ≤ C v+(if v=x then 1 else 0)+(if v=y then 1 else 0) := by
    change 1+_ ≤ (children T r v).length+_+_
    by_cases vr : v=r
    · subst v; simp; omega
    · have d := degree_children T r v; simp [vr] at d
      by_cases vx : v=x <;> by_cases vy : v=y <;> simp [vr,vx,vy] <;> grind
  have sum (xs : List (Fin n)) : xs.length + (xs.map fun v => if v=r then 2 else 0).sum ≤
      (xs.map C).sum+(xs.map fun v => if v=x then 1 else 0).sum+(xs.map fun v => if v=y then 1 else 0).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih => have := lower v; simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  have enough := sum (List.finRange n)
  have all : ((List.finRange n).map C).sum=n-1 := children_total T r
  rw [List.length_finRange,all,sum_indicator,sum_indicator,sum_indicator] at enough
  have := r.isLt; omega

theorem singleton_of_length {α : Type} (xs : List α) (h : xs.length=1) : ∃ v, xs=[v] := by
  cases xs with
  | nil => simp at h
  | cons v xs =>
    have ex : xs=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at h; omega
    exact ⟨v,by simp [ex]⟩

/-- A nonpath tree with exactly two degree-two vertices has a leaf on a branch vertex. -/
theorem branch_leaf_two {n} (T : FinTree n) (large : 5≤n) (a b : Fin n) (ab : a≠b)
    (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b) :
    ∃ l w, T.deg l=1 ∧ 3≤T.deg w ∧ T.adj w l=true := by
  obtain ⟨r,high⟩ := branch_for_two T large a b ab ds
  have da := (ds a).2 (.inl rfl); have db := (ds b).2 (.inr rfl)
  have ar : a≠r := fun e => by rw [e] at da; omega
  have br : b≠r := fun e => by rw [e] at db; omega
  have ca := degree_children T r a; have cb := degree_children T r b
  simp [ar] at ca; simp [br] at cb
  obtain ⟨x,hx⟩ := singleton_of_length (children T r a) (by omega)
  obtain ⟨y,hy⟩ := singleton_of_length (children T r b) (by omega)
  obtain ⟨l,lr,lx,ly,leaf⟩ := third_leaf T r x y high
  let w := parent T r l
  have adj := (parent_spec T r l lr).1
  have hm : l ∈ children T r w := (member_child ..).2 ⟨lr,rfl⟩
  have ha : w≠a := fun e => by rw [e,hx] at hm; simp [lx] at hm
  have hb : w≠b := fun e => by rw [e,hy] at hm; simp [ly] at hm
  have pos := List.length_pos_of_mem hm
  have d := degree_children T r w; have iff := ds w
  refine ⟨l,w,leaf,?_,adj⟩
  by_cases wr : w=r
  · simpa [wr] using high
  · simp [wr] at d; omega

def swapLast {q} (l v : Fin (q+1)) := if v=l then Fin.last q else if v=Fin.last q then l else v

theorem swapLast_inv {q} (l v : Fin (q+1)) : swapLast l (swapLast l v)=v := by
  by_cases same : l=Fin.last q <;> by_cases vl : v=l <;> by_cases last : v=Fin.last q <;>
    simp_all [swapLast,Ne.symm]

theorem lastify_leaf {q} (T : FinTree (q+1)) (l w : Fin (q+1)) (leaf : T.deg l=1)
    (adj : T.adj w l=true) :
    ∃ v : Fin q, (swapLast l v.castSucc=w) ∧ LastLeafAt (relabel T (swapLast l) (swapLast_inv l)) v := by
  have ne : w≠l := by intro e; subst w; simp [T.loopless] at adj
  have last : swapLast l (Fin.last q)=l := by unfold swapLast; split <;> simp_all
  have lift : ∃ v : Fin q, v.castSucc=swapLast l w := by
    have diff : swapLast l w≠Fin.last q := by intro e; have := congrArg (swapLast l) e; rw [swapLast_inv,last] at this; contradiction
    generalize he : swapLast l w=x at diff ⊢
    induction x using Fin.lastCases with
    | last => exact False.elim (diff rfl)
    | cast x => exact ⟨x,rfl⟩
  obtain ⟨v,hv⟩ := lift
  have back : swapLast l v.castSucc=w := by rw [hv,swapLast_inv]
  have wmem : w ∈ ((List.finRange (q+1)).filter (T.adj l)) :=
    List.mem_filter.mpr ⟨List.mem_finRange _,(T.symm l w).trans adj⟩
  obtain ⟨x,hx⟩ := singleton_of_length _ leaf
  rw [hx] at wmem; simp at wmem; subst x
  refine ⟨v,back,?_⟩
  intro u
  change T.adj (swapLast l (Fin.last q)) (swapLast l u.castSucc)=_
  rw [last]
  by_cases e : u=v
  · subst u; simp [back,(T.symm l w).trans adj]
  · have no : T.adj l (swapLast l u.castSucc) ≠ true := by
      intro yes
      have mem : swapLast l u.castSucc ∈ (List.finRange _).filter (T.adj l) :=
        List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
      rw [hx] at mem; simp at mem
      have equal := congrArg (swapLast l) (mem.trans back.symm)
      rw [swapLast_inv,swapLast_inv] at equal
      exact e (Fin.ext (congrArg (fun z : Fin (q+1) => z.val) equal))
    cases val : T.adj l (swapLast l u.castSucc) <;> simp_all

end AntimagicTrees
