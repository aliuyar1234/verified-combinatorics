import AntimagicTrees.Terminal

namespace AntimagicTrees

private theorem oldVertex {q} (v : Fin (q+1)) (h : v≠Fin.last q) : ∃ u : Fin q, u.castSucc=v := by
  induction v using Fin.lastCases with
  | last => exact False.elim (h rfl)
  | cast u => exact ⟨u,rfl⟩

private theorem castEq {q} (x y : Fin q) : x.castSucc=y.castSucc ↔ x=y :=
  ⟨fun e => Fin.ext (congrArg (fun v : Fin (q+1) => v.val) e),fun e => e ▸ rfl⟩

private theorem terminals_last {q} (odd : q%2=1) (large : 5≤q) (T : FinTree (q+1)) (w : Fin q)
    (leaf : LastLeafAt T w) (leafDeg : T.deg (Fin.last q)=1) (branch : 3≤T.deg w.castSucc)
    (a b : Fin (q+1)) (ab : a≠b) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b)
    (ta : hasLeafNeighbor T a) (tb : hasLeafNeighbor T b) (na : T.adj a b=false) : IsAntimagic T := by
  let U := deleteLastLeaf T w leaf
  have da := (ds a).2 (.inl rfl); have db := (ds b).2 (.inr rfl)
  obtain ⟨A,ca⟩ := oldVertex a (by intro e; rw [e] at da; omega)
  obtain ⟨B,cb⟩ := oldVertex b (by intro e; rw [e] at db; omega)
  have aw : A≠w := fun e => by rw [←ca,e] at da; omega
  have bw : B≠w := fun e => by rw [←cb,e] at db; omega
  have diff : A≠B := fun e => by rw [←ca,←cb,e] at ab; contradiction
  have formula v : T.deg v.castSucc=U.deg v+(if v=w then 1 else 0) := deleteLast_degree T w leaf v
  have dw := formula w; simp at dw
  have ds' v : U.deg v=2 ↔ v=A ∨ v=B ∨ (v=w ∧ T.deg w.castSucc=3) := by
    have d := ds v.castSucc
    rw [←ca,←cb,castEq,castEq] at d
    have f := formula v
    by_cases eq : v=w <;> simp_all [Ne.symm aw,Ne.symm bw]
  have nonadj : U.adj A B=false := by change T.adj A.castSucc B.castSucc=false; rwa [ca,cb]
  have terminal (x : Fin q) (xt : hasLeafNeighbor T x.castSucc) (xw : x≠w) : hasLeafNeighbor U x := by
    obtain ⟨l,ld,la⟩ := xt
    have old : l≠Fin.last q := by
      intro e; rw [e,T.symm,leaf] at la; simp [xw] at la
    obtain ⟨l',eq⟩ := oldVertex l old
    have lw : l'≠w := fun h => by rw [←eq,h] at ld; omega
    have f := formula l'; simp [lw,eq] at f
    exact ⟨l',by omega,by change T.adj x.castSucc l'.castSucc=true; rwa [eq]⟩
  by_cases degreeThree : T.deg w.castSucc=3
  · have root : (children U w w).length=2 := by have h := degree_children U w w; simp at h; omega
    have data v : (children U w v).length=1 ↔ v=A ∨ v=B := by
      have f := degree_children U w v; have d := ds' v
      by_cases eq : v=w
      · subst v; simp [root,Ne.symm aw,Ne.symm bw]
      · simp [eq,degreeThree] at d f; omega
    have cert := two_terminal_root_zero U w A B odd root aw bw diff ((data A).2 (.inl rfl))
      ((data B).2 (.inr rfl)) (fun v va vb h => (data v).1 h |>.elim va vb) nonadj
      (terminal A (ca ▸ ta) aw) (terminal B (cb ▸ tb) bw)
    exact extend_at_branch_or_support T w leaf w cert (.inl rfl) (by change 0<U.deg w; omega)
  · have exactly v : U.deg v=2 ↔ v=A ∨ v=B := by simpa [degreeThree] using ds' v
    obtain ⟨r,high,cert⟩ := branch_zero_two U odd large A B diff exactly nonadj
    exact extend_at_branch_or_support T w leaf r cert (.inr high) (by change 0<U.deg w; omega)

private theorem no_terminal_unary {q} (T : FinTree (q+1)) (odd : q%2=1)
    (a b : Fin (q+1)) (ab : a≠b) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b)
    (nt : ¬hasLeafNeighbor T b) : IsAntimagic T := by
  have da := (ds a).2 (.inl rfl); have db := (ds b).2 (.inr rfl)
  have aa := degree_children T a a; have bb := degree_children T a b
  simp at aa; simp [Ne.symm ab] at bb
  obtain ⟨z,eq⟩ := singleton_of_length (children T a b) (by omega)
  have hm := (member_child T a b z).1 (by simp [eq])
  have adj := (parent_spec T a z hm.1).1; rw [hm.2] at adj
  have dz := degree_children T a z; simp [hm.1] at dz
  have notleaf : T.deg z≠1 := fun h => nt ⟨z,h,adj⟩
  apply even_unary_antimagic odd T a b z ab (by omega) eq (by omega)
  intro v vb one
  have dv := degree_children T a v; have d := ds v
  by_cases va : v=a
  · subst v; omega
  · simp [va,one] at dv; omega

theorem even_exactly_two {q} (T : FinTree (q+1)) (odd : q%2=1) (large : 5≤q)
    (count : T.deg2Count=2) : IsAntimagic T := by
  obtain ⟨a,b,ab,ds⟩ := named_two T count
  by_cases ta : hasLeafNeighbor T a
  · by_cases tb : hasLeafNeighbor T b
    · have nonadj : T.adj a b=false := by
        cases ha : T.adj a b with
        | false => rfl
        | true =>
          obtain ⟨p,high,pa | pb⟩ := outer_branch T (by omega) a b ab ds ha
          · obtain ⟨l,dl,al⟩ := ta
            have db := (ds b).2 (.inr rfl)
            have ne : b≠l := fun e => by rw [e] at db; omega
            have h := adjacent_list_two T a b l ne ((ds a).2 (.inl rfl)) ha al p ((T.symm a p).trans pa)
            grind
          · obtain ⟨l,dl,bl⟩ := tb
            have da := (ds a).2 (.inl rfl)
            have ne : a≠l := fun e => by rw [e] at da; omega
            have h := adjacent_list_two T b a l ne ((ds b).2 (.inr rfl)) ((T.symm b a).trans ha) bl p
              ((T.symm b p).trans pb)
            grind
      obtain ⟨l,w,ld,high,lw⟩ := branch_leaf_two T (by omega) a b ab ds
      let sw := swapLast l
      let U := relabel T sw (swapLast_inv l)
      obtain ⟨v,back,leaf⟩ := lastify_leaf T l w ld lw
      change sw v.castSucc=w at back
      have inv x : sw (sw x)=x := swapLast_inv l x
      have sij (x y) : sw x=sw y ↔ x=y := ⟨fun e => by simpa [inv] using congrArg sw e,fun e => e ▸ rfl⟩
      have degree (x) : U.deg x=T.deg (sw x) := relabel_degrees T sw (swapLast_inv l) x
      have adj x y : U.adj (sw x) (sw y)=T.adj x y := by change T.adj (sw (sw x)) (sw (sw y))=_; rw [inv,inv]
      have has x (h : hasLeafNeighbor T x) : hasLeafNeighbor U (sw x) := by
        obtain ⟨k,d,ax⟩ := h; exact ⟨sw k,by rw [degree,inv,d],by rw [adj,ax]⟩
      have last : sw (Fin.last q)=l := by unfold sw swapLast; split <;> simp_all
      apply relabel_antimagic T sw (swapLast_inv l)
      apply terminals_last odd large U v leaf (by rw [degree,last,ld]) (by rwa [degree,back])
        (sw a) (sw b) (fun e => ab ((sij ..).1 e)) _ (has a ta) (has b tb) (by rwa [adj])
      intro z
      rw [degree,ds]
      have eq (x) : sw z=x ↔ z=sw x := ⟨fun e => by simpa [inv] using congrArg sw e,
        fun e => by rw [e,inv]⟩
      simp only [eq]
    · exact no_terminal_unary T odd a b ab ds tb
  · exact no_terminal_unary T odd b a (Ne.symm ab) (fun v => by rw [ds,or_comm]) ta

end AntimagicTrees
