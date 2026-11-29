import GracefulTrees.DiameterExtract

namespace GracefulTrees

private abbrev doubleStar (l r : Nat) : RootedPattern where
  size := 1+l+r
  edge j := (if j.val≤l then 0 else ⟨1,by omega⟩,j.succ)
  root := if h : r=0 then 0 else ⟨2+l,by omega⟩

private def starValue (l r v : Nat) :=
  if v=0 then r else if v=1 then 1+l+r else if v≤l+1 then r+v-1 else v-(l+2)

private def starLabel (l r : Nat) : RootedLabeling (doubleStar l r) := by
  let f (v : Fin (1+l+r+1)) : Fin (1+l+r+1) := ⟨starValue l r v.val,by
    have := v.isLt; unfold starValue; (repeat' split) <;> omega⟩
  have weight (j : Fin (1+l+r)) :
      edgeWeight (fun v => (f v).val) ((doubleStar l r).edge j) =
        if j.val=0 then l+1 else if j.val≤l then j.val else 2*l+r+2-j.val := by
    have := j.isLt
    simp only [edgeWeight,f,starValue,absDiff,Fin.val_succ]
    (repeat' split) <;> simp_all <;> omega
  refine ⟨f,?_,?_,?_,?_⟩
  · intro u v e
    have eq := congrArg Fin.val e
    change starValue l r u.val=starValue l r v.val at eq
    have hu : u.val<1+l+r+1 := u.isLt; have hv : v.val<1+l+r+1 := v.isLt
    unfold starValue at eq; apply Fin.ext; (repeat' split at eq) <;> omega
  · apply Fin.ext
    by_cases e : r=0
    · subst r; simp [f,starValue]
    · simp [f,starValue,e,Nat.add_comm]
  · intro i; rw [weight]; have hi : i.val<1+l+r := i.isLt; (repeat' split) <;> omega
  · intro i j eq; rw [weight,weight] at eq
    have hi : i.val<1+l+r := i.isLt; have hj : j.val<1+l+r := j.isLt
    apply Fin.ext; (repeat' split at eq) <;> omega

private theorem graceful_edge_center {n} (T : FinTree n) (a b : Fin n) (edge : T.adj a b=true)
    (covers : ∀ x, x=a ∨ x=b ∨ T.adj a x=true ∨ T.adj b x=true) : IsGraceful T := by
  have ne : a≠b := by intro eq; subst b; simp [T.loopless] at edge
  let all := (List.finRange n).filter (fun x => decide (x≠a ∧ x≠b))
  let left := all.filter (T.adj a)
  let right := all.filter (fun x => !(T.adj a x))
  let vs := a::b::(left++right)
  have ndAll : all.Nodup := (List.nodup_finRange n).filter _
  have inAll {x} : x∈all ↔ x≠a ∧ x≠b := by simp [all]
  have inLeft {x} : x∈left ↔ (x≠a ∧ x≠b) ∧ T.adj a x=true := by simp [left,inAll]
  have inRight {x} : x∈right ↔ (x≠a ∧ x≠b) ∧ T.adj a x=false := by simp [right,inAll]
  have nd : vs.Nodup := by
    simp only [vs,List.nodup_cons,List.mem_cons,List.mem_append,inLeft,inRight]
    refine ⟨by simp [ne],by simp,?_⟩
    apply List.pairwise_append.mpr
    refine ⟨ndAll.filter _,ndAll.filter _,?_⟩
    intro x hx y hy eq; subst y; exact Bool.noConfusion ((inLeft.mp hx).2.symm.trans (inRight.mp hy).2)
  have full (x : Fin n) : x∈vs := by
    simp only [vs,List.mem_cons,List.mem_append,inLeft,inRight]
    by_cases ha : x=a <;> by_cases hb : x=b <;> cases T.adj a x <;> simp_all
  have size : n=1+left.length+right.length+1 := by
    have upper := nd.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
    have lower := (List.nodup_finRange n).length_le_of_subset (l₂:=vs) (fun x _ => full x)
    simp [vs] at upper lower; omega
  let v (i : Fin (1+left.length+right.length+1)) := vs[i.val]'(by
    have := i.isLt; simp [vs]; omega)
  apply graceful_of_realizesPattern (starLabel left.length right.length)
  apply T.realizes_of_parent_numbering _ size v _ (fun _ => rfl) _ _
  · intro i j eq
    have p := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    have sep (u w : Fin (1+left.length+right.length+1)) (lt : u.val<w.val) : v u≠v w :=
      p _ _ _ _ lt
    by_cases lt : i.val<j.val
    · exact False.elim (sep i j lt eq)
    · by_cases gt : j.val<i.val
      · exact False.elim (sep j i gt eq.symm)
      · exact Fin.ext (by omega)
  · intro j; dsimp; split <;> simp_all <;> omega
  · intro j
    by_cases zero : j.val=0
    · simp [zero,v,vs,edge]
    · have hj : j.val<1+left.length+right.length := j.isLt
      have atChild : v j.succ = (left++right)[j.val-1]'(by simp; omega) := by
        have plus : j.val+1=(j.val-1)+2 := by omega
        simp [v,vs,plus]
      by_cases l : j.val≤left.length
      · have hit : v j.succ∈left := by
          rw [atChild,List.getElem_append_left (by omega)]; exact List.getElem_mem ..
        simpa [doubleStar,l,v,vs] using (inLeft.mp hit).2
      · have hit : v j.succ∈right := by
          rw [atChild,List.getElem_append_right (by omega)]; exact List.getElem_mem ..
        have facts := inRight.mp hit
        have hb := covers (v j.succ)
        have link : T.adj b (v j.succ)=true := by rcases hb with h|h|h|h <;> simp_all
        simpa [doubleStar,l,v,vs] using link

private theorem nearOne {n} {T : FinTree n} {k x a} (h : T.Steps k x a) (len : k≤1) :
    x=a ∨ T.adj a x=true := by
  cases h with
  | nil => exact Or.inl rfl
  | cons edge rest =>
    cases rest with
    | nil => exact Or.inr ((T.symm _ _).trans edge)
    | cons => omega

/-- Every tree covered by the ends of a central edge is a double star,
including stars and the single edge. -/
theorem diameter_three_trees (n : Nat) (hn : 1≤n) (T : FinTree n) (d : T.DiameterLe 3) :
    IsGraceful T := by
  obtain ⟨a,b,edge,_,cover⟩ := FinTree.diameter_centers hn d
  have near (x) : x=a ∨ x=b ∨ T.adj a x=true ∨ T.adj b x=true := by
    obtain ⟨k,len,h|h⟩ := cover x
    · rcases nearOne h len with h|h <;> simp_all
    · rcases nearOne h len with h|h <;> simp_all
  rcases edge with rfl|edge
  · by_cases other : ∃ b, b≠a
    · obtain ⟨b,ne⟩ := other
      have link := near b
      apply graceful_edge_center T a b (by simp_all) (fun x => ?_)
      rcases near x with h|h|h|h <;> simp_all
    · apply graceful_max_degree_two T hn
      intro v
      have all (x : Fin n) : x=a := Classical.byContradiction (fun h => other ⟨x,h⟩)
      have empty : (List.finRange n).filter (T.adj v)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _; simp [all x,all v,T.loopless]
      simp [FinTree.deg,empty]
  · exact graceful_edge_center T a b edge near

end GracefulTrees
