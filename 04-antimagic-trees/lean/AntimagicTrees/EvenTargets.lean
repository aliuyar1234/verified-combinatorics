import AntimagicTrees.EvenTwo

namespace AntimagicTrees

private theorem even_no_two {q} (T : FinTree (q+1)) (odd : q%2=1) (large : 5≤q)
    (bound : T.deg2Count≤2) (none : ∀ v, T.deg v≠2) : IsAntimagic T := by
  obtain ⟨r,hr⟩ := branch_at_most_two T (by omega) bound
  obtain ⟨l,lr,_,_,ld⟩ := third_leaf T r r r hr
  let w := parent T r l
  have lw := (parent_spec T r l lr).1
  have pos := List.length_pos_of_mem ((member_child T r w l).2 ⟨lr,rfl⟩)
  have high : 3≤T.deg w := by
    by_cases wr : w=r
    · simpa [wr] using hr
    · have d := degree_children T r w; simp [wr] at d; have := none w; omega
  let sw := swapLast l
  let RT := relabel T sw (swapLast_inv l)
  obtain ⟨v,back,leaf⟩ := lastify_leaf T l w ld lw
  let U := deleteLastLeaf RT v leaf
  have degree x : RT.deg x=T.deg (sw x) := relabel_degrees .. 
  have dv := deleteLast_degree RT v leaf v
  change RT.deg v.castSucc=U.deg v+(if v=v then 1 else 0) at dv
  change sw v.castSucc=w at back
  rw [degree,back] at dv
  have cert : GracefulAt U v := by
    apply gracefulAt_without_unary U v odd
    intro x hx
    have d := degree_children U v x
    have old := deleteLast_degree RT v leaf x
    change RT.deg x.castSucc=U.deg x+(if x=v then 1 else 0) at old
    have ne := none (sw x.castSucc)
    by_cases xv : x=v
    · subst x; simp [hx] at d; simp at dv; omega
    · rw [degree] at old; simp [xv] at old d; omega
  apply relabel_antimagic T sw (swapLast_inv l)
  exact extend_at_branch_or_support RT v leaf v cert (.inl rfl) (by change 0<U.deg v; simp at dv; omega)

private theorem even_one_named {q} (T : FinTree (q+1)) (odd : q%2=1) (large : 5≤q)
    (b : Fin (q+1)) (unique : ∀ v, T.deg v=2 ↔ v=b) : IsAntimagic T := by
  have db := (unique b).2 rfl
  have root := degree_children T b b
  simp [db] at root
  obtain ⟨x,y,childrenB⟩ : ∃ x y, children T b b=[x,y] := by
    cases eq : children T b b with
    | nil => simp_all
    | cons x tail =>
      cases tail with
      | nil => simp_all
      | cons y tail =>
        have nil : tail=[] := by
          apply List.length_eq_zero_iff.mp
          rw [eq] at root; simp only [List.length_cons] at root; omega
        exact ⟨x,y,by simp [nil]⟩
  have hnd : (children T b b).Nodup := ((List.nodup_finRange _).erase b).filter _
  have xy : x≠y := by simpa [childrenB] using hnd
  have hx := (member_child T b b x).1 (by simp [childrenB])
  have hy := (member_child T b b y).1 (by simp [childrenB])
  have ax := (parent_spec T b x hx.1).1; rw [hx.2] at ax
  have ay := (parent_spec T b y hy.1).1; rw [hy.2] at ay
  have branch : 3≤T.deg x ∨ 3≤T.deg y := by
    by_cases highX : 3≤T.deg x
    · exact .inl highX
    · apply Or.inr; apply Classical.byContradiction; intro highY
      have cx := degree_children T b x; have cy := degree_children T b y
      simp [hx.1] at cx; simp [hy.1] at cy
      have dx := unique x; have dy := unique y
      have xnil : children T b x=[] := List.length_eq_zero_iff.mp (by grind)
      have ynil : children T b y=[] := List.length_eq_zero_iff.mp (by grind)
      have subset (v) : v ∈ [b,x,y] := by
        apply rooted_induction T b (P := fun z => z ∈ [b,x,y]) (by simp) _ v
        intro u z hu hz
        simp at hu; rcases hu with rfl | rfl | rfl
        · simp [childrenB] at hz; simp; grind
        · simp [xnil] at hz
        · simp [ynil] at hz
      have limit := length_bound (List.nodup_finRange _) (fun v _ => subset v); simp at limit; omega
  have solve (r z : Fin (q+1)) (rb : r≠b) (zb : z≠b) (rz : r≠z)
      (ar : T.adj b r=true) (az : T.adj b z=true)
      (high : 3≤T.deg r) (different : T.deg r≠T.deg z+1) : IsAntimagic T := by
    have pb := parent_of_root_neighbor T r b rb ((T.symm r b).trans ar)
    have pz : parent T r z=b := by rcases adjacent_orientation T r b z az with h | h <;> grind
    have cr := degree_children T r r; simp at cr
    have cz := degree_children T r z; simp [Ne.symm rz] at cz
    have cb := degree_children T r b; simp [Ne.symm rb] at cb
    obtain ⟨u,cu⟩ := singleton_of_length (children T r b) (by omega)
    have mem := (member_child T r b z).2 ⟨Ne.symm rz,pz⟩; rw [cu] at mem; simp at mem; subst u
    apply even_unary_separated odd T r b z rb cu _ (.inr (by omega))
    intro v vb one
    have d := degree_children T r v; have u := unique v
    by_cases vr : v=r
    · subst v; omega
    · simp [vr,one] at d; omega
  by_cases high : 3≤T.deg x
  · by_cases diff : T.deg x≠T.deg y+1
    · exact solve x y hx.1 hy.1 xy ax ay high diff
    · have dy := unique y
      exact solve y x hy.1 hx.1 (Ne.symm xy) ay ax (by grind) (by omega)
  · have dx := unique x
    exact solve y x hy.1 hx.1 (Ne.symm xy) ay ax (branch.resolve_left high) (by grind)

theorem even_at_most_two : Target_EvenTrees_AtMostTwoDeg2 := by
  intro n large parity T bound
  by_cases four : n=4
  · subst n; exact antimagic_four T
  cases n with
  | zero => omega
  | succ q =>
    have size : 5≤q := by omega
    have odd : q%2=1 := by omega
    by_cases two : T.deg2Count=2
    · exact even_exactly_two T odd size two
    let ds := (List.finRange (q+1)).filter fun v => T.deg v==2
    have mem (v) : v ∈ ds ↔ T.deg v=2 := by simp [ds]
    have ln : ds.length≤1 := by change T.deg2Count≤1; omega
    cases e : ds with
    | nil =>
      exact even_no_two T odd size bound (fun v hd => by have h := (mem v).2 hd; simp [e] at h)
    | cons b tail =>
      have empty : tail=[] := by apply List.length_eq_zero_iff.mp; rw [e] at ln
                                 simp only [List.length_cons] at ln; omega
      subst tail
      apply even_one_named T odd size b
      intro v; simpa [e] using (mem v).symm

theorem all_at_most_two : Target_AllTrees_AtMostTwoDeg2 := by
  intro n size T count
  by_cases odd : n%2=1
  · exact isEdgeGraceful_implies_isAntimagic (meng_odd_at_most_two n (by omega) odd T count)
  · exact even_at_most_two n (by omega) (by omega) T count

end AntimagicTrees
