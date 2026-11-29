import AntimagicTrees.FourTransportPlan
import AntimagicTrees.FourPhysicalSlots

namespace AntimagicTrees

private theorem group_self {up : FourUp} (self : ∀ i j, up i=.inr j → up j=.inr j)
    {g} (hg : g∈fourChains up) : up g.1=.inr g.1 := by
  obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hg
  dsimp only at eq
  split at eq
  · contradiction
  · rename_i ne
    obtain rfl := Option.some.inj eq
    have pos : 0<((List.finRange 4).filter fun i => decide (up i=.inr j)).length := by simpa using ne
    obtain ⟨i,mem⟩ := List.exists_mem_of_length_pos pos
    exact self i j (of_decide_eq_true (List.mem_filter.mp mem).2)

structure FourPhysicalLayout {q} (T : FinTree q) (r : Fin q) where
  groups : FourGroups
  site : Fin 4 → Fin q
  away : ∀ i, site i≠r
  inj : ∀ i j, site i=site j → i=j
  names : ∀ v, v≠r → (T.deg v=2 ↔ ∃ i, site i=v)
  unary : ∀ i, (children T r (site i)).length=1
  base : FourSlots q
  point : ∀ v, slotLoad base v≤(children T r v).length ∧
    (children T r v).length-slotLoad base v≠1
  budget : (base.map fun p => p.2.2.2).sum≤20
  layout : ∀ spare∈[2,3], fourProfileCapacity groups spare =
    base.map Prod.snd ++ List.replicate ((base.map fun p => p.2.2.2).sum%2) (none,[],3) ++
    [(none,[],spare),(none,[],spare)]
  owner : ∀ s∈base, ∀ i, s.2.1=some i → s.1=site i
  pins : ∀ s∈base, ∀ i∈s.2.2.1, s.1=parent T r (site i)

theorem physical_layout_of_profile {q} (T : FinTree q) (r : Fin q) (branch : 2≤T.deg r)
    (site : Fin 4 → Fin q) (si : ∀ i j, site i=site j → i=j)
    (dg : ∀ i, T.deg (site i)=2) (away : ∀ i, site i≠r)
    (named : ∀ v, v≠r → (T.deg v=2 ↔ ∃ i, site i=v)) (P : FourNamedProfile)
    (chains : FourChainsMatch P.up (fourChains P.up))
    (link : ∀ i j, P.up i=.inl j → parent T r (site i)=site j)
    (regular : ∀ i j, P.up i=.inr j → P.up j=.inr j ∧
      parent T r (site i)=parent T r (site j) ∧ ∀ k, parent T r (site j)≠site k)
    (width : ∀ j, P.up j=.inr j → (P.regularWidth j).val=
      fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length)
    (different : ∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) :
    ∃ L : FourPhysicalLayout T r, L.groups=CanonicalFourGroups (groupedFourWidths P) := by
  let up := P.up
  let par i := parent T r (site i)
  let childrenCount v := (children T r v).length
  let w (i : Fin 4) := if up i=.inr i then (P.regularWidth i).val else 0
  have self i j (h : up i=.inr j) := (regular i j h).1
  have unary i : childrenCount (site i)=1 := by
    have h := degree_children T r (site i)
    simp [away,dg] at h
    unfold childrenCount; omega
  have nonunary v (outside : ∀ i, site i≠v) : childrenCount v≠1 := by
    have h := degree_children T r v
    by_cases eq : v=r
    · subst v; simp at h; unfold childrenCount; omega
    · have ne : T.deg v≠2 := fun hh => by obtain ⟨i,hi⟩ := (named v eq).1 hh; exact outside i hi
      simp [eq] at h; unfold childrenCount; omega
  have phys j (hj : up j=.inr j) : 2≤childrenCount (par j) := by
    have pos := List.length_pos_of_mem ((member_child T r (par j) (site j)).2 ⟨away j,rfl⟩)
    have ne := nonunary (par j) (fun k => Ne.symm ((regular j j hj).2.2 k))
    change 0<childrenCount (par j) at pos
    omega
  have spec j (hj : up j=.inr j) : w j≤childrenCount (par j) ∧
      (childrenCount (par j)-w j)%2=0 ∧ 2≤w j ∧ w j≤fourHeadCount up j+3 := by
    have h := phys j hj
    simp only [w,hj,ite_true,width j hj,fourReducedWidth]
    change (if childrenCount (par j)<fourHeadCount up j+2 then _ else _)≤_ ∧ _
    split <;> dsimp [par,childrenCount,up] at * <;> omega
  have plan := four_transport_checked up w chains self (fun j => by
    split <;> rename_i hj
    · exact (spec j hj).2.2
    · simp [w,hj])
  have key : fourTransportGroups up w=CanonicalFourGroups (groupedFourWidths P) := by
    apply congrArg CanonicalFourGroups
    apply List.map_congr_left
    intro g hg
    simp [w,group_self self hg]
  obtain ⟨renameInj,distinct,total,covered,located,layout⟩ := plan
  let geom : FourParentName → Fin q := Sum.elim site par
  let raw := fourBasePlan up w
  let base : FourSlots q := raw.map fun p => (geom p.1,p.2)
  let idx := fourRename up w
  have good {tag} (h : tag∈raw.map Prod.fst) : ∀ j, tag=.inr j → up j=.inr j := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    intro j hj
    have cert := (located p hp).2.2
    unfold fourTagWidth at cert
    rw [hj] at cert
    exact cert.1
  have gInj (x y : FourParentName) (hx : x∈raw.map Prod.fst) (hy : y∈raw.map Prod.fst)
      (eq : geom x=geom y) : x=y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (si i j eq)
      | inr j => exact False.elim ((regular j j (good hy j rfl)).2.2 i eq.symm)
    | inr i =>
      cases y with
      | inl j => exact False.elim ((regular i i (good hx i rfl)).2.2 j eq)
      | inr j => exact congrArg Sum.inr (different i j (good hx i rfl) (good hy j rfl) eq)
  have nd : (base.map Prod.fst).Nodup := by
    have h : ((raw.map Prod.fst).map geom).Nodup := List.pairwise_map.mpr (distinct.imp_of_mem (fun hx hy ne eq => ne (gInj _ _ hx hy eq)))
    simpa [base,List.map_map,Function.comp_def,raw] using h
  have point v : slotLoad base v≤childrenCount v ∧ childrenCount v-slotLoad base v≠1 := by
    by_cases mem : v∈base.map Prod.fst
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      rw [slotLoad_unique nd hs]
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      have cert := (located p hp).2.2
      unfold fourTagWidth at cert
      cases eq : p.1 with
      | inl i => simp [eq,geom,unary] at cert ⊢; omega
      | inr j =>
        rw [eq] at cert
        have h := spec j cert.1
        simp [geom,cert.2]; omega
    · rw [slotLoad_absent mem,Nat.sub_zero]
      refine ⟨Nat.zero_le _,nonunary v ?_⟩
      intro i eq
      obtain ⟨p,hp,hi⟩ := List.mem_map.mp (covered i)
      exact mem (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [geom,hi,eq]⟩)
  have baseSum : (base.map fun p => p.2.2.2).sum=planSize raw := by simp [base,planSize,List.map_map,Function.comp_def]
  have renamed v (vr : v≠r) : T.deg v=2 ↔ ∃ i, site (idx i)=v := by
    rw [named v vr]
    constructor
    · rintro ⟨j,rfl⟩
      have perm : ((List.finRange 4).map idx).Perm (List.finRange 4) := perm_of_subset_length
        (List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (renameInj _ _ eq)))
        (fun x _ => List.mem_finRange x) (by simp)
      obtain ⟨i,_,hi⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange j))
      exact ⟨i,congrArg site hi⟩
    · rintro ⟨i,rfl⟩; exact ⟨idx i,rfl⟩
  refine ⟨⟨fourTransportGroups up w,fun i => site (idx i),fun i => away _,
    fun i j h => renameInj i j (si _ _ h), renamed,fun i => unary _,base,point,baseSum ▸ total,?_,?_,?_⟩,key⟩
  · intro spare hs
    rw [layout spare hs,baseSum]
    simp [base,raw,List.map_map,Function.comp_def]
  · intro s h i own
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    simp [geom,(located p hp).1 i own,idx]
  · intro s h i pin
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have he := (located p hp).2.1 i pin
    cases eq : p.1 with
    | inl j => simpa [geom,eq,idx] using (link _ j (he.trans eq)).symm
    | inr j => simpa [geom,eq,idx,par] using (regular _ j (he.trans eq)).2.1.symm

end AntimagicTrees
