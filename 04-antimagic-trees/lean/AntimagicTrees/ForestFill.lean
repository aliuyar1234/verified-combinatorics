import AntimagicTrees.FixedReflection

namespace AntimagicTrees

private def forestEntries {n} (a b p s h : Fin n) (c : SwapCore) :=
  [(a,[c.firstChild]),(b,[c.secondChild]),(p,c.firstBlock),(s,c.secondBlock),(h,c.host)]

private theorem forestLengths {n sh} (a b p s h v : Fin n) (c : SwapCore)
    (width : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh) :
    (putBlocks (forestEntries a b p s h c) v).length=reservedSlots a b p s h v sh := by
  have l1 := congrArg Prod.fst width
  have l2 := congrArg (fun x : Nat × Nat × Nat => x.2.1) width
  have l3 := congrArg (fun x : Nat × Nat × Nat => x.2.2) width
  dsimp only at l1 l2 l3
  have cond (w : Fin n) (xs : List Nat) : (if v=w then xs else []).length =
      (if v=w then xs.length else 0) := by split <;> rfl
  simp only [forestEntries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,reservedSlots,cond,List.length_cons,List.length_nil,Nat.zero_add,l1,l2,l3]
  omega

theorem forest_blocks_with_spare {q n} (odd : q%2=1) (cap : Fin n → Nat)
    (total : ((List.finRange n).map cap).sum=q-1) (a b p s : Fin n)
    (ab : a≠b) (ap : a≠p) (as' : a≠s) (bp : b≠p) (bs : b≠s)
    (sh : GadgetShape) (plan : ForestPlan cap a b p s sh)
    (safe : q=11 → p=s → cap p%2=0 → 4≤cap p ∨ ∃ v, v≠a ∧ v≠b ∧ v≠p ∧ cap v=2) :
    ∃ (A B : Nat) (blocks : Fin n → List Nat), A≠B ∧ A<q ∧ B<q ∧
      ((List.finRange n).flatMap blocks).Perm ((List.range (q-1)).map (·+1)) ∧
      (∀ v, (blocks v).length=cap v) ∧ A ∈ blocks p ∧ B ∈ blocks s ∧
      (A+(blocks a).sum)%q=B ∧ (B+(blocks b).sum)%q=A ∧
      ∀ v, v≠a → v≠b → (blocks v).sum%q=0 := by
  let h := plan.host
  let slots := reservedSlots a b p s h
  let vs := List.finRange n
  have entryPerm (c : SwapCore) : (vs.flatMap (putBlocks (forestEntries a b p s h c))).Perm c.used := by
    simpa [vs,forestEntries,SwapCore.used,List.append_assoc] using putBlocks_perm (forestEntries a b p s h c)
  have eq (c : SwapCore) (w : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh) :
      (vs.map fun v => slots v sh).sum=2*pairBudget sh := by
    have e := (entryPerm c).length_eq
    rw [List.length_flatMap,budget_len sh c w] at e
    simpa only [slots,forestLengths a b p s h _ c w] using e
  have size := eq (catalogCore q sh false) (by cases sh <;> rfl)
  let rem := fun v => cap v-slots v sh
  have split (xs : List (Fin n)) : (xs.map cap).sum=(xs.map fun v => slots v sh).sum+(xs.map rem).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have fit := (plan.fit x).1
      change slots x sh≤cap x at fit
      simp only [List.map_cons,List.sum_cons,rem] at ih ⊢; omega
  have count := split vs
  change (vs.map cap).sum=q-1 at total
  rw [total,size] at count
  obtain ⟨c,ts,hc,tl,nd,valid⟩ := nonadjacent_core_packing odd sh (by omega)
  let F := putBlocks (forestEntries a b p s h c)
  have w := hc.2.2.2.2.2.2.2.2.2
  have len v : (F v).length=slots v sh := forestLengths a b p s h v c w
  have triples : ((vs.map fun v => rem v%2).sum)/2 ≤ ts.length := by
    have slot := slot_counts vs rem (fun v _ => (plan.fit v).2)
    by_cases ex : q=11 ∧ sh=.twoPairs
    · have par := plan.evenParent ex.2
      have same := plan.common.mp (.inl ex.2)
      have high := safe ex.1 same par
      have sp : slots p sh=2 := by simp [slots,reservedSlots,ex.2,widths,Ne.symm as',Ne.symm bs,same]
      obtain ⟨w,one⟩ : ∃ w, 0<pairSlots (rem w) := by
        rcases high with high | ⟨w,wa,wb,wp,capW⟩
        · exact ⟨p,by dsimp [pairSlots,rem]; rw [sp]; omega⟩
        · have ww : slots w sh=0 := by simp [slots,reservedSlots,ex.2,widths,wa,wb,wp,←same]
          exact ⟨w,by simp [pairSlots,rem,ww,capW]⟩
      have pl := ((List.perm_cons_erase (List.mem_finRange w)).map fun v => pairSlots (rem v)).sum_nat
      change (vs.map fun v => pairSlots (rem v)).sum=pairSlots (rem w)+_ at pl
      have bud : pairBudget sh=2 := by rw [ex.2]; rfl
      omega
    · simp [ex] at tl; omega
  obtain ⟨fill,zero,sz,part⟩ := fill_capacities cap total odd c.used hc.1 hc.2.1
    (by rw [budget_len sh c w]; omega) ts nd valid F (entryPerm c)
    (fun v => by rw [len]; exact (plan.fit v).1) (fun v => by rw [len]; exact (plan.fit v).2)
    (by simpa only [vs,rem,len] using triples)
  let blocks := fun v => F v++fill v
  have aa := hc.2.2.2.2.2.2.2.1
  have bb := hc.2.2.2.2.2.2.2.2.1
  have first : c.alpha∈F p := by simp [F,putBlocks,forestEntries,aa]
  have second : c.beta∈F s := by
    by_cases common : sh=.twoPairs ∨ sh=.commonOdd
    · have ps := plan.common.mp common
      simp only [common,↓reduceIte] at bb
      simp [F,putBlocks,forestEntries,ps,bb]
    · simp only [common,↓reduceIte] at bb
      simp [F,putBlocks,forestEntries,bb]
  have bound v x (hx : x∈F v) := (hc.2.1 x ((entryPerm c).mem_iff.mp
    (List.mem_flatMap.mpr ⟨v,List.mem_finRange v,hx⟩))).2.1
  have aVal := bound _ _ first; have bVal := bound _ _ second
  obtain ⟨ah,bh⟩ := plan.different
  change a≠h at ah; change b≠h at bh
  refine ⟨_,_,blocks,core_distinct hc,aVal,bVal,part,fun v => (sz v).symm,
    List.mem_append_left _ first,List.mem_append_left _ second,?_,?_,?_⟩
  · have fa : (F a).sum=c.firstChild := by simp [F,putBlocks,forestEntries,ab,ap,as',ah]
    change (c.alpha+(F a++fill a).sum)%q=c.beta
    rw [List.sum_append_nat,←Nat.add_assoc,fa,Nat.add_mod,hc.2.2.1,zero]; simp [Nat.mod_eq_of_lt bVal]
  · have fb : (F b).sum=c.secondChild := by simp [F,putBlocks,forestEntries,Ne.symm ab,bp,bs,bh]
    change (c.beta+(F b++fill b).sum)%q=c.alpha
    rw [List.sum_append_nat,←Nat.add_assoc,fb,Nat.add_mod,hc.2.2.2.1,zero]; simp [Nat.mod_eq_of_lt aVal]
  · intro v va vb
    have cond (w : Fin n) (xs : List Nat) (hx : xs.sum%q=0) :
        (if v=w then xs else []).sum%q=0 := by split <;> simp_all
    simp only [blocks,F,putBlocks,forestEntries,List.flatMap_cons,List.flatMap_nil,va,vb,↓reduceIte,
      List.nil_append,List.append_nil,List.sum_append_nat,Nat.add_mod,zero,
      cond p _ hc.2.2.2.2.1,cond s _ hc.2.2.2.2.2.1,cond h _ hc.2.2.2.2.2.2.1,Nat.zero_add,Nat.zero_mod]

theorem forest_blocks {q n} (odd : q%2=1) (cap : Fin n → Nat)
    (total : ((List.finRange n).map cap).sum=q-1) (a b p s : Fin n)
    (ab : a≠b) (ap : a≠p) (as' : a≠s) (bp : b≠p) (bs : b≠s)
    (sh : GadgetShape) (plan : ForestPlan cap a b p s sh)
    (safe : q=11 → p=s → cap p%2=0 → 4≤cap p) :
    ∃ (A B : Nat) (blocks : Fin n → List Nat), A≠B ∧ A<q ∧ B<q ∧
      ((List.finRange n).flatMap blocks).Perm ((List.range (q-1)).map (·+1)) ∧
      (∀ v, (blocks v).length=cap v) ∧ A ∈ blocks p ∧ B ∈ blocks s ∧
      (A+(blocks a).sum)%q=B ∧ (B+(blocks b).sum)%q=A ∧
      ∀ v, v≠a → v≠b → (blocks v).sum%q=0 :=
  forest_blocks_with_spare odd cap total a b p s ab ap as' bp bs sh plan
    (fun e ps par => .inl (safe e ps par))

end AntimagicTrees
