import AntimagicTrees.FourNine

namespace AntimagicTrees

/-- The center of an odd spider can be fixed at residue zero, including when
several subdivisions occur along the same arm. -/
theorem odd_four_spider_at {n} (T : FinTree n) (r : Fin n) (large : 9≤n)
    (odd : n%2=1) (count : T.deg2Count=4) (unique : ∀ v, v≠r → T.deg v≤2) : GracefulAt T r := by
  obtain ⟨s,high,parity⟩ := even_branch_of_four T odd count
  have sr : s=r := by by_cases eq : s=r <;> grind [unique s]
  subst s
  obtain ⟨a,b,c,d,nd,names⟩ := four_names T count
  have listed v : v∈[a,b,c,d] ↔ T.deg v=2 := by simp [names]
  have out : r∉[a,b,c,d] := by rw [listed]; omega
  have dr := degree_children T r r; simp at dr
  apply four_chains_at_even_root T r a b c d odd large (List.nodup_cons.mpr ⟨out,nd⟩) (by omega)
  · intro v hv; have de := degree_children T r v
    have vr : v≠r := fun e => out (e ▸ hv)
    have two := (listed v).1 hv; simp [vr,two] at de; omega
  · intro v hv; by_cases vr : v=r
    · subst v; omega
    have de := degree_children T r v; have low := unique v vr
    have ne : T.deg v≠2 := fun h => hv ((listed v).2 h)
    simp [vr] at de; omega
  · intro v hv; have vr : v≠r := fun e => out (e ▸ hv)
    by_cases pr : parent T r v=r
    · simp [pr]
    have pos := List.length_pos_of_mem ((member_child T r (parent T r v) v).2 ⟨vr,rfl⟩)
    have de := degree_children T r (parent T r v)
    have low := unique _ pr; simp [pr] at de
    exact List.mem_cons.mpr (.inr ((listed _).2 (by omega)))

private theorem count_after_spider_leaf {q} (T : FinTree (q+1)) (l r : Fin (q+1)) (w : Fin q)
    (leaf : T.deg l=1) (count : T.deg2Count=4) (high : 5≤T.deg r)
    (back : swapLast l w.castSucc=r)
    (last : LastLeafAt (relabel T (swapLast l) (swapLast_inv l)) w) :
    (deleteLastLeaf (relabel T (swapLast l) (swapLast_inv l)) w last).deg2Count=4 := by
  let sw := swapLast l
  let R := relabel T sw (swapLast_inv l)
  let U := deleteLastLeaf R w last
  have degrees v : T.deg (sw v.castSucc)=U.deg v+(if v=w then 1 else 0) := by
    rw [←relabel_degrees T sw (swapLast_inv l)]; exact deleteLast_degree R w last v
  have same v : (T.deg (sw v.castSucc)==2)=(U.deg v==2) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    by_cases vw : v=w
    · subst v; have dw := degrees w; change sw w.castSucc=r at back
      rw [back] at dw ⊢; simp at dw; omega
    · simp [degrees,vw]
  have mapped : ((List.finRange (q+1)).map sw).Perm (List.finRange (q+1)) :=
    perm_of_subset_length (List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq =>
      ne (by simpa only [swapLast_inv,sw] using congrArg sw eq)))) (fun v _ => List.mem_finRange v) (by simp)
  have casts : (List.finRange (q+1)).Perm ((List.finRange q).map Fin.castSucc ++ [Fin.last q]) := by
    apply perm_of_subset_length (List.nodup_finRange _)
    · intro v _; induction v using Fin.lastCases <;> simp [List.mem_map]
    · simp
  have len := (((casts.map sw).symm.trans mapped).filter (fun v => T.deg v==2)).length_eq
  have lastL : sw (Fin.last q)=l := by simp [sw,swapLast]
  change ((List.finRange q).filter fun v => U.deg v==2).length=4
  change ((List.finRange (q+1)).filter fun v => T.deg v==2).length=4 at count
  simp only [List.map_append,List.map_cons,List.map_nil,List.filter_append,List.length_append,
    lastL,List.filter_map,List.length_map,Function.comp_def] at len
  simpa [List.filter_cons,leaf,same,count] using len

/-- In an even spider with at least five arms, four subdivisions leave
an unsubdivided arm. Delete that leaf and restore it with the maximum label. -/
theorem even_four_spider {q} (T : FinTree (q+1)) (r : Fin (q+1)) (odd : q%2=1)
    (large : 9≤q) (count : T.deg2Count=4) (high : 5≤T.deg r)
    (unique : ∀ v, v≠r → T.deg v≤2) : IsAntimagic T := by
  obtain ⟨a,b,c,d,_,names⟩ := four_names T count
  have leaf : ∃ l, T.adj r l=true ∧ T.deg l=1 := by
    apply Classical.byContradiction; intro no
    let ns := (List.finRange (q+1)).filter (T.adj r)
    have sub v (hv : v∈ns) : v∈[a,b,c,d] := by
      have edge := (List.mem_filter.mp hv).2
      have vr : v≠r := fun e => by subst v; simp [T.loopless] at edge
      have de := degree_children T r v; simp [vr] at de
      have low := unique v vr
      have ne : T.deg v≠1 := fun eq => no ⟨v,edge,eq⟩
      simpa using (names v).1 (by omega)
    have bound := length_bound (List.nodup_finRange _ |>.filter (T.adj r)) sub
    change T.deg r≤4 at bound; omega
  obtain ⟨l,edge,degree⟩ := leaf
  obtain ⟨w,back,last⟩ := lastify_leaf T l r degree edge
  let sw := swapLast l
  let R := relabel T sw (swapLast_inv l)
  let U := deleteLastLeaf R w last
  have co := count_after_spider_leaf T l r w degree count high back last
  have degrees v : T.deg (sw v.castSucc)=U.deg v+(if v=w then 1 else 0) := by
    rw [←relabel_degrees T sw (swapLast_inv l)]; exact deleteLast_degree R w last v
  change sw w.castSucc=r at back
  have own := degrees w; rw [back] at own; simp at own
  have others v (vw : v≠w) : U.deg v≤2 := by
    have ne : sw v.castSucc≠r := by
      intro eq; have e := congrArg sw (eq.trans back.symm)
      simp only [sw,swapLast_inv] at e; exact vw (Fin.ext (congrArg (fun u : Fin (q+1) => u.val) e))
    have := unique _ ne; simpa [degrees,vw] using this
  apply relabel_antimagic T sw (swapLast_inv l)
  exact extend_at_branch_or_support R w last w (odd_four_spider_at U w large odd co others)
    (.inl rfl) (by change 0<U.deg w; omega)

end AntimagicTrees
