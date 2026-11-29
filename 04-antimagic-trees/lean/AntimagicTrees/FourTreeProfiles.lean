import AntimagicTrees.FourProfileChains
import AntimagicTrees.FourProfileCoverage

namespace AntimagicTrees

def groupedFourWidths (P : FourNamedProfile) : FourGroups :=
  (fourChains P.up).map fun g => (g.2.map List.length,(P.regularWidth g.1).val)

private theorem chain_group_size {up : Fin 4 → FourParentName} {g : Fin 4 × List (List (Fin 4))}
    (mem : g∈fourChains up) : g.2.length=fourHeadCount up g.1 ∧ 0<g.2.length := by
  obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp mem
  dsimp only at eq
  split at eq
  · contradiction
  · rename_i nonempty
    obtain rfl := Option.some.inj eq
    simp only [List.length_map, fourHeadCount, true_and]
    simpa using nonempty

private theorem group_for_head {up : Fin 4 → FourParentName} {j : Fin 4}
    (head : up j=.inr j) : ∃ g∈fourChains up, g.1=j := by
  have mem : j∈(List.finRange 4).filter (fun i => decide (up i=.inr j)) :=
    List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true head⟩
  have pos := List.length_pos_of_mem mem
  unfold fourChains
  have nonempty : ((List.finRange 4).filter (fun i => decide (up i=.inr j))).isEmpty=false := by
    simp only [List.isEmpty_eq_false_iff]
    intro eq
    rw [eq] at pos
    contradiction
  exact ⟨_,List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [nonempty]; rfl⟩,rfl⟩

/-- The finite table supplies both core choices for the canonical grouping
of the named sites in an actual rooted tree. -/
theorem four_tree_profile_rows_separated_mem {q} (T : FinTree q) (r : Fin q) (branch : 3≤T.deg r)
    (site : Fin 4 → Fin q) (inj : ∀ i j, site i=site j → i=j)
    (named : ∀ v, T.deg v=2 ↔ ∃ i, site i=v) (near : ∃ i, parent T r (site i)=r) :
    ∃ (P : FourNamedProfile) (a b : SignedCore 4),
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) ∧
      CanonicalFourGroups (groupedFourWidths P)∈fourProfileTable.map Prod.fst ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨P,unary,single,regular,width,different,big⟩ := four_named_profile_separated T r branch site inj named near
  have matchGroups := four_chains_match P.up single (fun i => depth T r (site i))
    (fun i j h => (unary i j h).2)
  let gs := fourChains P.up
  have sep : (gs.map Prod.fst).Nodup := matchGroups.1
  have perm : (gs.flatMap fun g => g.2.flatten).Perm (List.finRange 4) := matchGroups.2.1
  have len := length_bound (ys:=List.finRange 4) sep (fun x _ => List.mem_finRange x)
  have num : (groupedFourWidths P).length≤4 := by simpa [groupedFourWidths,gs] using len
  have total : ((groupedFourWidths P).map fun g => g.1.sum).sum=4 := by
    simpa [groupedFourWidths,gs,List.length_flatMap,List.length_flatten,List.map_map,Function.comp_def]
      using perm.length_eq
  have bounds g (hg : g∈groupedFourWidths P) : FourGroupBounds g := by
    obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hg
    obtain ⟨he,hp⟩ := chain_group_size hm
    let heads := (List.finRange 4).filter fun i => decide (P.up i=.inr h.1)
    have pos : 0<heads.length := by change 0<fourHeadCount _ _; rwa [←he]
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
    have atHead : P.up i=.inr h.1 := of_decide_eq_true (List.mem_filter.mp hi).2
    obtain ⟨self,_,outside⟩ := regular _ _ atHead
    let p := parent T r (site h.1)
    have notsite : T.deg p≠2 := by
      intro hs
      obtain ⟨k,hk⟩ := (named p).1 hs
      exact outside k hk.symm
    have apart j : site j≠r := by
      have h := (named (site j)).2 ⟨j,rfl⟩
      intro eq; rw [eq] at h; omega
    have cap := length_bound (ys:=children T r p)
      (List.pairwise_map.mpr (((List.nodup_finRange 4).filter _).imp fun ne eq => ne (inj _ _ eq)))
      (xs:=heads.map site) (by
        intro v hv
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
        exact (member_child ..).2 ⟨apart k,(regular _ _ (of_decide_eq_true (List.mem_filter.mp hk).2)).2.1⟩)
    rw [List.length_map] at cap
    have enough : 2≤(children T r p).length := by
      have d := degree_children T r p
      by_cases pr : p=r
      · rw [pr] at d ⊢
        simp at d
        omega
      · simp [pr] at d
        omega
    have wd := four_reduced_width_spec cap enough
    have hw := width _ self
    have atMost := List.length_filter_le (fun i => decide (P.up i=.inr h.1)) (List.finRange 4)
    change fourHeadCount P.up h.1≤(List.finRange 4).length at atMost
    rw [List.length_finRange] at atMost
    have mapped : (h.2.map List.length).length=h.2.length := List.length_map _
    dsimp only [FourGroupBounds,Prod.fst,Prod.snd]
    refine ⟨?_,by omega,?_,?_,?_,?_⟩
    · intro eq; rw [eq] at mapped; simp at mapped; omega
    · intro n hn
      obtain ⟨ch,hc,rfl⟩ := List.mem_map.mp hn
      exact List.length_pos_iff.mpr ((matchGroups.2.2 h hm).2 ch hc).1
    · rw [hw]; exact wd.2.1
    · rw [mapped,he,hw]; exact wd.1
    · rw [mapped,he,hw]; exact wd.2.2.1
  obtain ⟨j,hj,high⟩ := big
  obtain ⟨g,hg,eq⟩ := group_for_head hj
  have branchGroup : ∃ g∈groupedFourWidths P, 3≤g.2 :=
    ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,by simpa [eq] using high⟩
  obtain ⟨a,b,ha,hb⟩ := four_profile_coverage _ num total bounds branchGroup
  exact ⟨P,a,b,matchGroups,fun i j h => (unary i j h).1,
    regular,width,different,four_profile_member _ num total bounds branchGroup,ha,hb⟩

theorem four_tree_profile_rows_separated {q} (T : FinTree q) (r : Fin q) (branch : 3≤T.deg r)
    (site : Fin 4 → Fin q) (inj : ∀ i j, site i=site j → i=j)
    (named : ∀ v, T.deg v=2 ↔ ∃ i, site i=v) (near : ∃ i, parent T r (site i)=r) :
    ∃ (P : FourNamedProfile) (a b : SignedCore 4),
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨P,a,b,m,u,g,w,d,_,x,y⟩ := four_tree_profile_rows_separated_mem T r branch site inj named near
  exact ⟨P,a,b,m,u,g,w,d,x,y⟩

theorem four_tree_profile_rows {q} (T : FinTree q) (r : Fin q) (branch : 3≤T.deg r)
    (site : Fin 4 → Fin q) (inj : ∀ i j, site i=site j → i=j)
    (named : ∀ v, T.deg v=2 ↔ ∃ i, site i=v) (near : ∃ i, parent T r (site i)=r) :
    ∃ (P : FourNamedProfile) (a b : SignedCore 4),
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨P,a,b,m,u,g,w,_,x,y⟩ := four_tree_profile_rows_separated T r branch site inj named near
  exact ⟨P,a,b,m,u,g,w,x,y⟩

/-- Every odd tree with exactly four sites has a branching root and a
verified pair of initial cores for its actual chain and width profile. -/
theorem four_abstract_cores_separated_mem {q} (T : FinTree q) (odd : q%2=1) (four : T.deg2Count=4) :
    ∃ (r : Fin q) (site : Fin 4 → Fin q) (P : FourNamedProfile) (a b : SignedCore 4),
      3≤T.deg r ∧ (∀ i j, site i=site j → i=j) ∧ (∀ v, T.deg v=2 ↔ ∃ i, site i=v) ∧
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) ∧
      CanonicalFourGroups (groupedFourWidths P)∈fourProfileTable.map Prod.fst ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨r,s,branch,ds,atRoot⟩ := four_branch_parent T odd four
  obtain ⟨a,b,c,d,nd,names⟩ := four_names T four
  let site (i : Fin 4) := [a,b,c,d].get i
  have inj (i j) (eq : site i=site j) : i=j := by
    have off := List.pairwise_iff_getElem.mp nd
    by_cases lt : i.val<j.val
    · exact False.elim (off _ _ i.isLt j.isLt lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (off _ _ j.isLt i.isLt gt eq.symm)
    exact Fin.ext (by omega)
  have named v : T.deg v=2 ↔ ∃ i, site i=v := by
    rw [names]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases all with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  obtain ⟨i,h⟩ := (named s).1 ds
  have near : ∃ i, parent T r (site i)=r := ⟨i,by rw [h,atRoot]⟩
  obtain ⟨P,x,y,props⟩ := four_tree_profile_rows_separated_mem T r branch site inj named near
  exact ⟨r,site,P,x,y,branch,inj,named,props⟩

theorem four_abstract_cores_separated {q} (T : FinTree q) (odd : q%2=1) (four : T.deg2Count=4) :
    ∃ (r : Fin q) (site : Fin 4 → Fin q) (P : FourNamedProfile) (a b : SignedCore 4),
      3≤T.deg r ∧ (∀ i j, site i=site j → i=j) ∧ (∀ v, T.deg v=2 ↔ ∃ i, site i=v) ∧
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨r,site,P,a,b,br,si,na,m,u,g,w,d,_,x,y⟩ := four_abstract_cores_separated_mem T odd four
  exact ⟨r,site,P,a,b,br,si,na,m,u,g,w,d,x,y⟩

theorem four_abstract_cores {q} (T : FinTree q) (odd : q%2=1) (four : T.deg2Count=4) :
    ∃ (r : Fin q) (site : Fin 4 → Fin q) (P : FourNamedProfile) (a b : SignedCore 4),
      3≤T.deg r ∧ (∀ i j, site i=site j → i=j) ∧ (∀ v, T.deg v=2 ↔ ∃ i, site i=v) ∧
      FourChainsMatch P.up (fourChains P.up) ∧
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j) ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 2 a ∧
      FitsFourProfile (CanonicalFourGroups (groupedFourWidths P)) 3 b := by
  obtain ⟨r,site,P,a,b,br,si,na,m,u,g,w,_,x,y⟩ := four_abstract_cores_separated T odd four
  exact ⟨r,site,P,a,b,br,si,na,m,u,g,w,x,y⟩

end AntimagicTrees
