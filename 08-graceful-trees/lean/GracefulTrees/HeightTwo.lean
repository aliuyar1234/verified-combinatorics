import GracefulTrees.DiameterExtract
import GracefulTrees.LevelTransfer

namespace GracefulTrees.FinTree

/-- Number all children of the center consecutively, before the grandchildren.
A parent of a grandchild is always one of these numbered children. -/
theorem diameter_four_numbering {n} (T : FinTree n) (hn : 1≤n) (d : T.DiameterLe 4) :
    ∃ (q m : Nat) (parent : Fin q → Fin (q+1)), m≤q ∧
      (∀ j, if j.val<m then (parent j).val=0 else 1≤(parent j).val ∧ (parent j).val≤m) ∧
      RealizesPattern T (LevelTransfer.parentPattern q parent) := by
  classical
  obtain ⟨r,near⟩ := diameter_four_center hn d
  let hubs := (List.finRange n).filter (T.adj r)
  let leaves := (List.finRange n).filter (fun x => decide (x≠r) && !(T.adj r x))
  let vs := r::(hubs++leaves)
  have hub (x) : x∈hubs ↔ T.adj r x=true := by simp [hubs]
  have leaf (x) : x∈leaves ↔ x≠r ∧ T.adj r x=false := by simp [leaves]
  have nd : vs.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [hub,leaf,T.loopless],List.pairwise_append.mpr ⟨(List.nodup_finRange _).filter _,
      (List.nodup_finRange _).filter _,?_⟩⟩
    intro x hx y hy eq; subst y
    exact Bool.noConfusion (((hub x).mp hx).symm.trans ((leaf x).mp hy).2)
  have full (x : Fin n) : x∈vs := by
    simp only [vs,List.mem_cons,List.mem_append,hub,leaf]
    by_cases eq : x=r <;> cases T.adj r x <;> simp_all
  let m := hubs.length
  let q := m+leaves.length
  have len : vs.length=q+1 := by simp [vs,q,m]
  have sz : n=q+1 := by
    have a := (List.nodup_finRange n).length_le_of_subset (l₂:=vs) (fun x _ => full x)
    have b := nd.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
    simp only [len,List.length_finRange] at a b; omega
  let v (i : Fin (q+1)) := vs[i.val]'(by rw [len]; exact i.isLt)
  have child (j : Fin q) : v j.succ=(hubs++leaves)[j.val]'(by
    simp only [List.length_append]; exact j.isLt) := rfl
  have hChild (j : Fin q) (hj : j.val<m) : v j.succ∈hubs := by
    rw [child,List.getElem_append_left hj]; exact List.getElem_mem ..
  have outer (j : Fin q) (hj : ¬j.val<m) :
      ∃ i : Fin (q+1), (1≤i.val ∧ i.val≤m) ∧ T.adj (v i) (v j.succ)=true := by
    have mem : v j.succ∈leaves := by
      rw [child,List.getElem_append_right (by change hubs.length≤j.val; omega)]
      exact List.getElem_mem ..
    have facts := (leaf _).mp mem
    rcases near (v j.succ) with eq|adj|⟨u,toU,toR⟩
    · exact False.elim (facts.1 eq)
    · rw [T.symm,facts.2] at adj; contradiction
    · have uh := (hub u).mpr ((T.symm ..).trans toR)
      have ih := List.idxOf_lt_length_of_mem uh
      let i : Fin (q+1) := ⟨hubs.idxOf u+1,by dsimp [q,m]; omega⟩
      have hit : v i=u := by
        change (hubs++leaves)[hubs.idxOf u]'(by simp; omega)=u
        rw [List.getElem_append_left ih,List.getElem_idxOf ih]
      exact ⟨i,⟨by simp [i],by change hubs.idxOf u+1≤hubs.length; omega⟩,
        by rw [hit,T.symm]; exact toU⟩
  let p (j : Fin q) : Fin (q+1) := if hj : j.val<m then 0 else (outer j hj).choose
  have bounds (j : Fin q) : if j.val<m then (p j).val=0 else 1≤(p j).val ∧ (p j).val≤m := by
    split <;> rename_i h
    · simp [p,h]
    · simpa [p,h] using (outer j h).choose_spec.1
  refine ⟨q,m,p,by dsimp [q]; omega,bounds,?_⟩
  apply T.realizes_of_parent_numbering _ sz v _ (fun _ => rfl) _ _
  · intro i j eq
    have pair := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    have diff (u w : Fin (q+1)) (h : u.val<w.val) : v u≠v w := pair _ _ _ _ h
    by_cases lt : i.val<j.val
    · exact False.elim (diff _ _ lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (diff _ _ gt eq.symm)
    exact Fin.ext (by omega)
  · intro j; change (p j).val≤j.val
    have b := bounds j; split at b <;> omega
  · intro j; change T.adj (v (p j)) (v j.succ)=true
    by_cases h : j.val<m
    · simpa [p,h,v,vs] using (hub _).mp (hChild j h)
    · simpa [p,h] using (outer j h).choose_spec.2

end GracefulTrees.FinTree
