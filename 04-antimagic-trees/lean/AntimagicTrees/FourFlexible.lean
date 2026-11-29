import AntimagicTrees.FourPhysicalSlots

namespace AntimagicTrees

def FourFlexibleValid (C : SignedCore 4) : Prop :=
  C.indices.length≤9 ∧ (signedIndices C.indices).Nodup ∧
  (C.blocks.flatMap SignedBlock.labels).Perm (signedIndices C.indices) ∧
  (C.blocks.filterMap SignedBlock.owner).Perm (List.finRange 4) ∧
  (C.blocks.flatMap SignedBlock.pins).Perm (List.finRange 4) ∧
  (∀ i j, C.incoming i=C.incoming j → i=j) ∧
  (∀ i j, C.partner i=C.partner j → i=j) ∧
  ∀ b∈C.blocks, b.width=b.labels.length ∧
    (∀ i∈b.pins, C.incoming i∈b.labels) ∧
    match b.owner with
    | none => b.labels.sum%(C.modulus : Int)=0
    | some i => b.width=1 ∧ (C.incoming i+b.labels.sum)%(C.modulus : Int)=C.incoming (C.partner i)%(C.modulus : Int)

instance (C : SignedCore 4) : Decidable (FourFlexibleValid C) := by
  unfold FourFlexibleValid
  have dec (b : SignedBlock 4) : Decidable (match b.owner with
    | none => b.labels.sum%(C.modulus : Int)=0
    | some i => b.width=1 ∧ (C.incoming i+b.labels.sum)%(C.modulus : Int)=C.incoming (C.partner i)%(C.modulus : Int)) := by
    cases b.owner <;> infer_instance
  infer_instance

def FitsFlexibleFour (groups : FourGroups) (spare : Nat) (core : SignedCore 4) : Prop :=
  FourFlexibleValid core ∧ core.modulus=0 ∧ 2≤core.indices.length ∧
  core.indices=(List.range core.indices.length).map (·+1) ∧
  let caps := fourProfileCapacity groups spare
  caps.length=core.blocks.length ∧ ∀ pair∈caps.zip core.blocks,
    pair.1.1=pair.2.owner ∧ pair.1.2.1=pair.2.pins ∧
    pair.2.width≤pair.1.2.2 ∧ pair.1.2.2-pair.2.width≠1

instance (groups spare core) : Decidable (FitsFlexibleFour groups spare core) := by
  unfold FitsFlexibleFour
  infer_instance

theorem four_flexible_of_fits {gs spare core} (h : FitsFourProfile gs spare core) :
    FitsFlexibleFour gs spare core := by
  obtain ⟨⟨a,b,c,d,e,f,g,_,i⟩,rest⟩ := h
  refine ⟨⟨a,b,c,d,e,f,g,?_⟩,rest⟩
  intro block hm
  obtain ⟨wd,pins,atBlock⟩ := i block hm
  refine ⟨wd,pins,?_⟩
  cases eq : block.owner <;> simpa [eq] using atBlock

private def labelData {q} (xs : List ((Fin q × FourCapacity) × SignedBlock 4)) :=
  putBlocks (xs.map fun ((v,_),b) => (v,b.labels))

private theorem slot_fit {q} (slots : FourSlots q) (bs : List (SignedBlock 4))
    (len : slots.length=bs.length)
    (bounds : ∀ p∈slots.zip bs, p.2.labels.length≤p.1.2.2.2 ∧ p.1.2.2.2-p.2.labels.length≠1)
    (v : Fin q) : (labelData (slots.zip bs) v).length≤slotLoad slots v ∧
      slotLoad slots v-(labelData (slots.zip bs) v).length≠1 := by
  induction slots generalizing bs with
  | nil => simp [labelData,putBlocks,slotLoad]
  | cons s ss ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have hb := bounds (s,b) (by simp)
      dsimp only at hb
      have ht := ih bs (by simpa using len) (fun p hp => bounds p (by simp [hp]))
      by_cases eq : s.1=v
      · simp [labelData,putBlocks,slotLoad,eq] at ht ⊢
        omega
      · simpa [labelData,putBlocks,slotLoad,eq,Ne.symm eq] using ht

theorem gracefulAt_of_flexible_row {q} (T : FinTree q) (r : Fin q) (large : 57≤q)
    (odd : q%2=1) (gs : FourGroups) (spare : Nat) (C : SignedCore 4)
    (ok : FitsFlexibleFour gs spare C) (site : Fin 4 → Fin q) (apart : ∀ i, site i≠r)
    (si : ∀ i j, site i=site j → i=j) (unary : ∀ i, (children T r (site i)).length=1)
    (slots : FourSlots q) (layout : slots.map Prod.snd=fourProfileCapacity gs spare)
    (owner : ∀ s∈slots, ∀ i, s.2.1=some i → s.1=site i)
    (pin : ∀ s∈slots, ∀ i∈s.2.2.1, s.1=parent T r (site i))
    (capacity : ∀ v, slotLoad slots v≤(children T r v).length ∧
      (children T r v).length-slotLoad slots v≠1) : GracefulAt T r := by
  obtain ⟨valid,modulus,lo,initial,lens,zipOK⟩ := ok
  obtain ⟨hi,_,labels,owners,heads,vi,pi,blocks⟩ := valid
  rw [←layout,List.length_map] at lens
  let xs := slots.zip C.blocks
  have projection : xs.map Prod.snd=C.blocks := List.map_snd_zip (by omega)
  have checked p (hp : p∈xs) :=
    zipOK (p.1.2,p.2) (by
      rw [←layout,List.zip_map_left]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩)
  have each p (hp : p∈xs) := blocks p.2 (projection ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
  have inSlots p (hp : p∈xs) : p.1∈slots := List.of_mem_zip hp |>.1
  let data := labelData xs
  have member p (hp : p∈xs) x (hx : x∈p.2.labels) : x∈data p.1.1 :=
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,by simpa using hx⟩
  have fits v := slot_fit slots C.blocks lens (fun p hp => by
    have h := (checked p hp).2.2
    rwa [(each p hp).1] at h) v
  have cap v := capacity v
  have bound v : (data v).length≤(children T r v).length := Nat.le_trans (fits v).1 (cap v).1
  have room v : (children T r v).length-(data v).length≠1 := by
    have h := fits v
    change (data v).length≤_ ∧ _-(data v).length≠1 at h
    have := cap v
    omega
  let e := C.indices.length
  have init : signedIndices C.indices=signedPairs e := by
    change C.indices=(List.range e).map (·+1) at initial
    rw [initial]
    simp [signedIndices,signedPairs,List.flatMap_map]
  have all : ((List.finRange q).flatMap data).Perm (signedPairs e) := by
    apply (putBlocks_perm _).trans
    rw [←init]
    rw [←projection,List.flatMap_map] at labels
    simpa only [List.flatMap_map,Function.comp_def] using labels
  apply gracefulAt_of_joined_four_prefixes T r large odd lo hi site apart si C.incoming vi
    C.partner pi data all _ _ _ bound room
  · intro i
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (heads.mem_iff.mpr (List.mem_finRange i))
    obtain ⟨p,hm,eq⟩ := List.mem_map.mp (projection.symm ▸ hb)
    subst b
    have hc := (checked p hm).2.1
    rw [←pin _ (inSlots p hm) i (hc ▸ hp)]
    exact member p hm _ ((each p hm).2.1 i hp)
  · intro i
    obtain ⟨b,hb,own⟩ := List.mem_filterMap.mp (owners.mem_iff.mpr (List.mem_finRange i))
    obtain ⟨p,hm,eq⟩ := List.mem_map.mp (projection.symm ▸ hb)
    subst b
    obtain ⟨width,_,block⟩ := each p hm
    rw [own] at block
    obtain ⟨x,hx⟩ := singleton_of_length p.2.labels (width ▸ block.1)
    have mem := member p hm x (by simp [hx])
    rw [owner _ (inSlots p hm) i ((checked p hm).1.trans own)] at mem
    have cap' := bound (site i)
    rw [unary] at cap'
    have pos := List.length_pos_of_mem mem
    obtain ⟨y,hy⟩ := singleton_of_length (data (site i)) (by omega)
    have same : x=y := by simpa [hy] using mem
    simpa [hy,←same,hx,modulus] using block.2
  · intro v outside
    have zero p (hp : p∈xs) (eq : p.1.1=v) : p.2.labels.sum=0 := by
      have h := (each p hp).2.2
      cases own : p.2.owner with
      | some i => exact False.elim (outside i ((owner _ (inSlots p hp) _ ((checked p hp).1.trans own)).symm.trans eq))
      | none => simpa [own,modulus] using h
    have sum (ys : List ((Fin q × FourCapacity) × SignedBlock 4)) (sub : ∀ p∈ys,p∈xs) :
        (labelData ys v).sum=0 := by
      induction ys with
      | nil => rfl
      | cons p ps ih =>
        have tail := ih (fun p hp => sub _ (by simp [hp]))
        by_cases eq : p.1.1=v
        · simpa [labelData,putBlocks,List.flatMap_cons,eq,List.sum_append_int,
            zero p (sub _ (by simp)) eq] using tail
        · simpa [labelData,putBlocks,List.flatMap_cons,Ne.symm eq] using tail
    exact sum xs (fun _ h => h)

end AntimagicTrees
