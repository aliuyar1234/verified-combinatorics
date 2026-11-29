import AntimagicTrees.ThreeSiblings
import AntimagicTrees.ExtendAtBranch

namespace AntimagicTrees

theorem four_names {n} (T : FinTree n) (count : T.deg2Count=4) :
    ∃ a b c d : Fin n, [a,b,c,d].Nodup ∧
      ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c ∨ v=d := by
  let xs := (List.finRange n).filter fun v => T.deg v==2
  have len : xs.length=4 := count
  obtain ⟨a,b,c,d,eq⟩ : ∃ a b c d, xs=[a,b,c,d] := by
    revert len
    generalize xs=ys
    intro len
    cases ys with
    | nil => simp at len
    | cons a as =>
      cases as with
      | nil => simp at len
      | cons b bs =>
        cases bs with
        | nil => simp at len
        | cons c cs =>
          cases cs with
          | nil => simp at len
          | cons d ds =>
            have nil : ds=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
            exact ⟨a,b,c,d,by simp [nil]⟩
  have mem v : v∈xs ↔ T.deg v=2 := by simp [xs]
  refine ⟨a,b,c,d,eq ▸ (List.nodup_finRange n).filter _,?_⟩
  intro v; simpa [eq] using (mem v).symm

/-- Four degree-two neighbors of one vertex, with zero residue at that vertex. -/
theorem four_at_center {n} (T : FinTree n) (r : Fin n) (odd : n%2=1)
    (count : T.deg2Count=4) (near : ∀ v, T.deg v=2 → T.adj r v=true)
    (room : T.deg r≠5) : GracefulAt T r := by
  obtain ⟨a,b,c,d,nd,names⟩ := four_names T count
  have listed v : v∈[a,b,c,d] ↔ T.deg v=2 := by simp [names]
  have root v (hv : v∈[a,b,c,d]) : r≠v := by
    intro eq; subst v; have := near r ((listed r).1 hv); simp [T.loopless] at this
  have adj v (hv : v∈[a,b,c,d]) := near v ((listed v).1 hv)
  have width := length_bound nd (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v,adj v hv⟩)
  change 4≤T.deg r at width
  have hr := degree_children T r r
  simp at hr
  apply four_cycle_at T r a b c d r r odd
  · apply List.nodup_cons.mpr; exact ⟨fun h => root r h rfl,nd⟩
  all_goals first | (apply parent_of_root_neighbor <;> first | apply root; simp | apply adj; simp) | skip
  · intro v; have e := degree_children T r v
    by_cases vr : v=r
    · subst v; have := names r; grind
    · simp [vr] at e; rw [←names]; omega
  · intro v; by_cases vr : v=r
    · subst v; simp; omega
    · simp [vr]

/-- All odd orders, with no restriction on the common neighbor's degree. -/
theorem odd_four_common_neighbor {n} (T : FinTree n) (p : Fin n) (odd : n%2=1)
    (count : T.deg2Count=4) (near : ∀ v, T.deg v=2 → T.adj p v=true) :
    IsEdgeGraceful T := by
  by_cases five : T.deg p=5
  · obtain ⟨r,a,b,c,nd,names⟩ := four_names T count
    have dp v (hv : v∈[r,a,b,c]) : T.deg v=2 := (names v).2 (by simpa using hv)
    have dr := dp r (by simp)
    have rp : r≠p := by intro eq; subst r; omega
    have root := degree_children T r r; simp at root
    have width := degree_children T r p; simp [Ne.symm rp] at width
    have pr := parent_of_root_neighbor T r p rp ((T.symm r p).trans (near r dr))
    have atP v (hv : v∈[a,b,c]) : parent T r v=p := by
      have dv := dp v (by simp [hv])
      rcases adjacent_orientation T r p v (near v dv) with h | h
      · simp at nd hv; grind
      · exact h.1
    apply GracefulAt.edgeGraceful
    apply three_siblings_four_slots T r p a b c odd
    · have da := dp a (by simp); have db := dp b (by simp); have dc := dp c (by simp)
      simp at nd ⊢; grind
    · exact atP a (by simp)
    · exact atP b (by simp)
    · exact atP c (by simp)
    · omega
    · omega
    · intro v; have eq := degree_children T r v; have ns := names v
      by_cases vr : v=r
      · subst v; simp at nd; grind
      · simp [vr] at eq ns; omega
  · exact (four_at_center T p odd count near five).edgeGraceful

/-- Attaching a leaf at the center extends its odd-order four-site labeling. -/
theorem even_four_at_center_leaf {q} (T : FinTree (q+1)) (r l : Fin (q+1)) (odd : q%2=1)
    (count : T.deg2Count=4) (near : ∀ v, T.deg v=2 → T.adj r v=true)
    (leaf : T.deg l=1) (edge : T.adj r l=true) (high : 5≤T.deg r) (room : T.deg r≠6) :
    IsAntimagic T := by
  let sw := swapLast l
  let R := relabel T sw (swapLast_inv l)
  obtain ⟨w,back,last⟩ := lastify_leaf T l r leaf edge
  let U := deleteLastLeaf R w last
  have de (v) := deleteLast_degree R w last v
  have degrees (v) : T.deg (sw v.castSucc)=U.deg v+(if v=w then 1 else 0) := by
    rw [←relabel_degrees T sw (swapLast_inv l)]; exact de v
  change sw w.castSucc=r at back
  have dw := degrees w; rw [back] at dw; simp at dw
  have same v : U.deg v=2 ↔ T.deg (sw v.castSucc)=2 := by
    by_cases vw : v=w
    · subst v; rw [back]; omega
    · simp [degrees,vw]
  have inv (v) : sw (sw v)=v := swapLast_inv l v
  have mapped : ((List.finRange (q+1)).map sw).Perm (List.finRange (q+1)) :=
    perm_of_subset_length (List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq =>
      h (by simpa only [inv] using congrArg sw eq))) (fun v _ => List.mem_finRange v) (by simp)
  have casts : (List.finRange (q+1)).Perm ((List.finRange q).map Fin.castSucc ++ [Fin.last q]) := by
    apply perm_of_subset_length (List.nodup_finRange _)
    · intro v _; induction v using Fin.lastCases <;> simp [List.mem_map]
    · simp
  have lastL : sw (Fin.last q)=l := by simp [sw,swapLast]
  have eq := ((casts.map sw).symm.trans mapped).filter (fun v => T.deg v==2)
  have len := eq.length_eq
  simp only [List.map_append,List.map_cons,List.map_nil,List.filter_append,List.length_append,
    lastL] at len
  have co : U.deg2Count=4 := by
    change ((List.finRange q).filter fun v => U.deg v==2).length=4
    change ((List.finRange (q+1)).filter fun v => T.deg v==2).length=4 at count
    simp only [List.filter_map,List.length_map,Function.comp_def] at len
    have test v : (T.deg (sw v.castSucc)==2)=(U.deg v==2) := by
      apply Bool.eq_iff_iff.mpr
      simpa using (same v).symm
    simpa [List.filter_cons,leaf,test,count] using len
  have neigh v (hv : U.deg v=2) : U.adj w v=true := by
    change T.adj (sw w.castSucc) (sw v.castSucc)=true
    rw [back]; exact near _ ((same v).1 hv)
  apply relabel_antimagic T sw (swapLast_inv l)
  exact extend_at_branch_or_support R w last w (four_at_center U w odd co neigh (by omega))
    (.inl rfl) (by change 0<U.deg w; omega)

end AntimagicTrees
