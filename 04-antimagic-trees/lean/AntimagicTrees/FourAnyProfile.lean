import AntimagicTrees.FourGeometryCommon

namespace AntimagicTrees

private theorem regular_names {q} (T : FinTree q) (r : Fin q)
    (site : Fin 4 → Fin q) (injective : ∀ i j, site i=site j → i=j)
    (two : ∀ i, T.deg (site i)=2) (apart : ∀ i, site i≠r) :
    ∃ P : FourNamedProfile,
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j ∧
          depth T r (site j)<depth T r (site i)) ∧
      (∀ i i' j, P.up i=.inl j → P.up i'=.inl j → i=i') ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧
          ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) := by
  classical
  let par i := parent T r (site i)
  let representative (v : Fin q) := if h : ∃ i, par i=v then h.choose else (0 : Fin 4)
  have rep i : par (representative (par i))=par i := by
    have ex : ∃ j, par j=par i := ⟨i,rfl⟩
    simpa [representative,ex] using ex.choose_spec
  let up (i : Fin 4) : FourParentName :=
    if h : ∃ j, site j=par i then .inl h.choose else .inr (representative (par i))
  have atSite i j (h : up i=.inl j) : par i=site j := by
    unfold up at h
    split at h
    · rename_i found
      exact (congrArg site (Sum.inl.inj h).symm ▸ found.choose_spec).symm
    · contradiction
  have atRegular i j (h : up i=.inr j) :
      up j=.inr j ∧ par i=par j ∧ ∀ k, par j≠site k := by
    unfold up at h
    split at h
    · contradiction
    · rename_i outside
      obtain rfl := Sum.inr.inj h
      have eq := rep i
      refine ⟨?_,eq.symm,?_⟩
      · simp [up,eq,outside]
      · intro k h
        exact outside ⟨k,h.symm.trans eq⟩
  let width j := fourReducedWidth (fourHeadCount up j) (children T r (par j)).length
  have bound j : width j<8 := by
    have lt := List.length_filter_le (fun i => decide (up i = .inr j)) (List.finRange 4)
    simp only [List.length_finRange] at lt
    unfold width fourReducedWidth fourHeadCount
    split <;> omega
  let P : FourNamedProfile := ⟨up,fun j => ⟨width j,bound j⟩⟩
  refine ⟨P,?_,?_,atRegular,fun _ _ => rfl,?_⟩
  · intro i j h
    have eq := atSite i j h
    exact ⟨eq,eq ▸ (parent_spec T r (site i) (apart i)).2⟩
  · intro i i' j h h'
    have wd := degree_children T r (site j)
    simp [apart,two] at wd
    obtain ⟨v,hv⟩ := singleton_of_length (children T r (site j)) (by omega)
    have one k (hk : up k=.inl j) : site k=v := by
      have mem := (member_child T r (site j) (site k)).2 ⟨apart k,atSite k j hk⟩
      simpa [hv] using mem
    exact injective _ _ ((one i h).trans (one i' h').symm)
  · intro i j hi hj eq
    have fixed (k : Fin 4) (hk : up k=.inr k) : representative (par k)=k := by
      unfold up at hk
      split at hk <;> simp_all
    exact (fixed i hi).symm.trans ((congrArg representative eq).trans (fixed j hj))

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

theorem four_geometry_profile {q} (T : FinTree q) (r : Fin q) (branch : 2≤T.deg r)
    (site : Fin 4 → Fin q) (inj : ∀ i j, site i=site j → i=j)
    (two : ∀ i, T.deg (site i)=2) (apart : ∀ i, site i≠r)
    (named : ∀ v, v≠r → (T.deg v=2 ↔ ∃ i, site i=v)) :
    ∃ L : FourPhysicalLayout T r, ∃ raw : FourGroups,
      L.groups=CanonicalFourGroups raw ∧ raw.length≤4 ∧ (raw.map fun g => g.1.sum).sum=4 ∧
      ∀ g∈raw, FourGroupBounds g := by
  obtain ⟨P,unary,single,regular,width,different⟩ := regular_names T r site inj two apart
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
      · have notsite : T.deg p≠2 := fun hs => by
          obtain ⟨k,hk⟩ := (named p pr).1 hs
          exact outside k hk.symm
        simp [pr] at d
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
  obtain ⟨L,key⟩ := physical_layout_of_profile T r branch site inj two apart named P matchGroups
    (fun i j h => (unary i j h).1) regular width different
  exact ⟨L,groupedFourWidths P,key,num,total,bounds⟩

end AntimagicTrees
