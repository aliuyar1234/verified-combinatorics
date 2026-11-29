import AntimagicTrees.MaxSwap

namespace AntimagicTrees

/-- Reserve the maximum edge at one unary site and exchange the two remaining
    unary residues. The root itself can have degree two. -/
theorem even_cut_and_swap {q} (T : FinTree (q+1)) (odd : q%2=1) (r a b c z : Fin (q+1))
    (distinct : [r,a,b,c].Nodup)
    (arity : ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c)
    (unary : children T r c=[z]) (za : z≠a) (zb : z≠b)
    (na : T.adj a b=false) (defect : T.deg r≠T.deg z+1)
    (safe : q=11 → parent T r a=parent T r b →
      (children T r (parent T r a)).length%2=0 → 4≤(children T r (parent T r a)).length ∨ ((children T r r).length=2 ∧ parent T r a≠r)) : IsAntimagic T := by
  have hnd := distinct; simp at hnd
  obtain ⟨_,⟨ab,ac⟩,bc⟩ := hnd
  have rnc : r≠c := by grind
  have ar : a≠r := by grind
  have br : b≠r := by grind
  let p := parent T r a
  let s := parent T r b
  have sameV (v) (vr : v≠r) : v≠parent T r v := by have h := (parent_spec T r v vr).2; intro e; rw [←e] at h; omega
  have ap := sameV a ar; have bs := sameV b br
  have adjA := (parent_spec T r a ar).1
  have adjB := (parent_spec T r b br).1
  have ass : a≠s := by intro e; change a=parent T r b at e; rw [←e,na] at adjB; contradiction
  have bp : b≠p := by intro e; change b=parent T r a at e; rw [←e,T.symm b a,na] at adjA; contradiction
  have apartCut (v) (vr : v≠r) (vz : v≠z) : parent T r v≠c := by
    intro e; have h := (member_child T r c v).2 ⟨vr,e⟩; rw [unary] at h; simp at h; grind
  have pc := apartCut a ar (Ne.symm za); have sc := apartCut b br (Ne.symm zb)
  let raw := fun v => (children T r v).length
  let cap := fun v => if v=c then 0 else raw v
  have total := cap_cut_total T r c (by simp [unary])
  change ((List.finRange _).map cap).sum=q-1 at total
  have nv (v) : raw v=1 ↔ v=a ∨ v=b ∨ v=c := arity v
  have ca : cap a=1 := by simp [cap,ac,(nv a).2 (.inl rfl)]
  have cb : cap b=1 := by simp [cap,bc,(nv b).2 (.inr (.inl rfl))]
  have rest (v) (va : v≠a) (vb : v≠b) : cap v≠1 := by by_cases h : v=c <;> simp [cap,h] <;> grind [nv v]
  have lower (v) (vr : v≠r) (vz : v≠z) (pa : parent T r v≠a) (pb : parent T r v≠b) :
      2≤cap (parent T r v) := by
    have pc' := apartCut v vr vz
    have pos := List.length_pos_of_mem ((member_child T r (parent T r v) v).2 ⟨vr,rfl⟩)
    have ne := nv (parent T r v)
    change 0<raw (parent T r v) at pos
    simp [cap,pc']; grind
  have cp := lower a ar (Ne.symm za) (Ne.symm ap) (Ne.symm bp)
  have cs := lower b br (Ne.symm zb) (Ne.symm ass) (Ne.symm bs)
  have modulusEven : ∀ n : Nat, n%2=1 → (n-1)%2=0 := by intro n hn; omega
  have usable : ∀ (i j u v : Fin (q+1)), i≠j → i≠u → i≠v → j≠u → j≠v →
      cap i=1 → cap j=1 → (∀ t, t≠i → t≠j → cap t≠1) → 2≤cap u → 2≤cap v →
      (q=11 → u=v → cap u%2=0 → 4≤cap u ∨ ∃ w, w≠i ∧ w≠j ∧ w≠u ∧ cap w=2) → (cap u%2=1 → cap v%2=1) →
      ∃ (A B : Nat) (blocks : Fin (q+1) → List Nat), A≠B ∧ A<q ∧ B<q ∧
        ((List.finRange _).flatMap blocks).Perm ((List.range (q-1)).map (·+1)) ∧
        (∀ t, (blocks t).length=cap t) ∧ A∈blocks u ∧ B∈blocks v ∧
        (A+(blocks i).sum)%q=B ∧ (B+(blocks j).sum)%q=A ∧
        ∀ t, t≠i → t≠j → (blocks t).sum%q=0 := by
    intro i j u v ij iu iv ju jv ci cj others cu cv safe' order
    obtain ⟨sh,⟨plan⟩⟩ := forest_plan_ordered cap i j u v (by rw [total]; exact modulusEven q odd)
      ij iu iv ju jv ci cj others cu cv order
    exact forest_blocks_with_spare odd cap total i j u v ij iu iv ju jv sh plan safe'
  have safeP (e : q=11) (ps : p=s) : cap p%2=0 → 4≤cap p ∨ ∃ w, w≠a ∧ w≠b ∧ w≠p ∧ cap w=2 := by
    intro par
    rcases safe e ps (by simpa [cap,pc,raw,p] using par) with hi | ⟨root,np⟩
    · exact .inl (by simpa [cap,pc,raw,p] using hi)
    · exact .inr ⟨r,Ne.symm ar,Ne.symm br,Ne.symm np,by simp [cap,raw,rnc,root]⟩
  obtain ⟨A,B,blocks,neq,la,lb,perm,sz,ma,mb,sa,sb,others⟩ :
      ∃ (A B : Nat) (blocks : Fin (q+1) → List Nat), A≠B ∧ A<q ∧ B<q ∧
        ((List.finRange _).flatMap blocks).Perm ((List.range (q-1)).map (·+1)) ∧
        (∀ t, (blocks t).length=cap t) ∧ A∈blocks p ∧ B∈blocks s ∧
        (A+(blocks a).sum)%q=B ∧ (B+(blocks b).sum)%q=A ∧
        ∀ t, t≠a → t≠b → (blocks t).sum%q=0 := by
    by_cases ord : cap p%2=1 → cap s%2=1
    · exact usable a b p s ab ap ass bp bs ca cb rest cp cs safeP ord
    · obtain ⟨B,A,X,ne,hb,ha,pm,len,mb,ma,sb,sa,ot⟩ := usable b a s p (Ne.symm ab) bs bp ass ap cb ca
        (fun t tb ta => rest t ta tb) cs cp (fun e h par => by
          rw [h] at par ⊢
          rcases safeP e h.symm par with hi | ⟨w,wa,wb,wp,ww⟩
          · exact .inl hi
          · exact .inr ⟨w,wb,wa,wp,ww⟩) (by omega)
      exact ⟨A,B,X,Ne.symm ne,ha,hb,pm,len,ma,mb,sa,sb,fun t ta tb => ot t tb ta⟩
  let X := fun v => blocks v++(if v=c then [q] else [])
  have empty : blocks c=[] := List.length_eq_zero_iff.mp (by simp [sz,cap])
  have size v : (children T r v).length=(X v).length := by
    by_cases e : v=c
    · subst v; simp [X,unary,empty]
    · simp [X,e,sz,cap,raw]
  apply max_swap_finish odd T r c z a b z rnc ar br ab unary (by grind)
    (by simpa using defect) X size (append_max (by omega) c blocks perm) (by simp [X,empty]) A B neq
    (List.mem_append_left _ ma) (List.mem_append_left _ mb)
  · simpa [X,ac,Nat.mod_eq_of_lt lb] using sa
  · simpa [X,bc,Nat.mod_eq_of_lt la] using sb
  · intro v va vb; by_cases e : v=c <;> simp [X,e,empty,others v va vb]

private theorem forest_under_root {q} (T : FinTree (q+1)) (odd : q%2=1) (r a b c z : Fin (q+1))
    (distinct : [a,b,c].Nodup) (names : ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c)
    (root : 3≤T.deg r) (unary : children T r c=[z]) (nz : T.deg z≠2)
    (na : T.adj a b=false) (defect : T.deg r≠T.deg z+1)
    (safe : q=11 → parent T r a=parent T r b →
      (children T r (parent T r a)).length%2=0 → 4≤(children T r (parent T r a)).length) : IsAntimagic T := by
  have nr := names r
  apply even_cut_and_swap T odd r a b c z
  · simp at distinct ⊢; grind
  · intro v
    have d := degree_children T r v
    have h := names v
    by_cases vr : v=r
    · subst v; simp at d; grind
    · simp [vr] at d; omega
  · exact unary
  · have := names a; grind
  · have := names b; grind
  · exact na
  · exact defect
  · intro e ps par; exact .inl (safe e ps par)

theorem even_forest {q} (T : FinTree (q+1)) (odd : q%2=1) (r a b c z : Fin (q+1))
    (distinct : [a,b,c].Nodup) (names : ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c)
    (root : 3≤T.deg r) (unary : children T r c=[z]) (nz : T.deg z≠2)
    (na : T.adj a b=false) (defect : T.deg r≠T.deg z+1) : IsAntimagic T := by
  by_cases safe : q=11 → parent T r a=parent T r b →
      (children T r (parent T r a)).length%2=0 → 4≤(children T r (parent T r a)).length
  · exact forest_under_root T odd r a b c z distinct names root unary nz na defect safe
  simp only [Classical.not_imp] at safe
  obtain ⟨_,same,even,small⟩ := safe
  let p := parent T r a
  have da : T.deg a=2 := (names a).2 (.inl rfl)
  have db : T.deg b=2 := (names b).2 (.inr (.inl rfl))
  have dc : T.deg c=2 := (names c).2 (.inr (.inr rfl))
  have ar : a≠r := by grind
  have br : b≠r := by grind
  have ca := (member_child T r p a).2 ⟨ar,rfl⟩
  have cb := (member_child T r p b).2 ⟨br,same.symm⟩
  have pos := List.length_pos_of_mem ca
  change ¬4≤(children T r p).length at small
  have two : (children T r p).length=2 := by change (children T r p).length%2=0 at even; omega
  have degP := degree_children T r p
  have pr : p≠r := by intro e; rw [e] at degP two; simp at degP; omega
  have high : T.deg p=3 := by simp [pr,two] at degP; omega
  have pa := parent_of_root_neighbor T p a (by grind) (parent_spec T r a ar).1
  have edgeB := (parent_spec T r b br).1
  rw [←same] at edgeB
  have pb := parent_of_root_neighbor T p b (by grind) edgeB
  have cn : c≠p := by grind
  have cd := degree_children T p c
  simp [cn,dc] at cd
  obtain ⟨w,cw⟩ := singleton_of_length (children T p c) (by omega)
  have hw := (member_child T p c w).1 (by simp [cw])
  have nw : T.deg w≠2 := by
    intro e; rcases (names w).1 e with eq|eq|eq
    · subst w; grind
    · subst w; grind
    · subst w; have hh := (parent_spec T p c cn).2; rw [hw.2] at hh; omega
  apply forest_under_root T odd p a b c w distinct names (by omega) cw nw na (by omega)
  intro _ _ par; rw [pa] at par
  have d := degree_children T p p; simp at d; omega

end AntimagicTrees
