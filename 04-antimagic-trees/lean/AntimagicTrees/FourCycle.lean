import AntimagicTrees.ChainTrees
import AntimagicTrees.ExtendedTargets

namespace AntimagicTrees

def cycleUsed (q t : Nat) :=
  [1,q-1,t,q-t,t-1,q-(t+1),q-(t-1),t+1]

def cyclePacking (q t : Nat) (ts : List IndexTriple) : Prop :=
  2 ≤ t ∧ 2*(t+1)<q ∧ (cycleUsed q t).Nodup ∧
  ts.length=((q-1)/2-4)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧
  ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p,
    x∉cycleUsed q t ∧ q-x∉cycleUsed q t

theorem cycleSupply {q : Nat} (size : 9≤q) (odd : q%2=1) :
    ∃ t ts, cyclePacking q t ts := by
  by_cases large : 27≤q
  · obtain ⟨alt,ts,len,nd,valid⟩ := catalog_packings large odd .commonOdd
    let t := if alt then 4 else 3
    refine ⟨t,ts,?_,?_,?_,?_,nd,?_⟩
    · cases alt <;> decide
    · cases alt <;> simp [t] <;> omega
    · cases alt <;> simp [t,cycleUsed] <;> omega
    · cases alt <;> simpa [excluded] using len
    · intro p hp
      obtain ⟨ad,avoid⟩ := valid p hp
      refine ⟨ad,?_⟩
      intro x hx
      have ne := avoid x hx
      obtain ⟨i,j,k⟩ := p
      simp [admissible] at ad
      simp [tripleIndices] at hx
      cases alt <;> simp [excluded] at ne <;> simp [t,cycleUsed] <;> omega
  · by_cases eq : q=9
    · subst q; exact ⟨3,[],by unfold cyclePacking; decide⟩
    by_cases eq : q=11
    · subst q; exact ⟨3,[],by unfold cyclePacking; decide⟩
    by_cases eq : q=13
    · subst q; exact ⟨3,[],by unfold cyclePacking; decide⟩
    by_cases eq : q=15
    · subst q; exact ⟨4,[(2,6,7)],by unfold cyclePacking; decide⟩
    by_cases eq : q=17
    · subst q; exact ⟨4,[(2,6,8)],by unfold cyclePacking; decide⟩
    by_cases eq : q=19
    · subst q; exact ⟨3,[(5,6,8)],by unfold cyclePacking; decide⟩
    by_cases eq : q=21
    · subst q; exact ⟨4,[(2,9,10),(6,7,8)],by unfold cyclePacking; decide⟩
    by_cases eq : q=23
    · subst q; exact ⟨3,[(5,7,11),(6,8,9)],by unfold cyclePacking; decide⟩
    by_cases eq : q=25
    · subst q; exact ⟨3,[(5,6,11),(7,8,10)],by unfold cyclePacking; decide⟩
    omega

set_option maxHeartbeats 1500000 in
/-- Four unary sites in two sibling pairs. Each parent supplies two opposite
    incoming labels. If the parents coincide, it supplies both pairs. -/
theorem four_cycle_at {q : Nat} (T : FinTree q) (r a b c d p s : Fin q)
    (odd : q%2=1) (nd : [r,a,b,c,d].Nodup)
    (pa : parent T r a=p) (pc : parent T r c=p)
    (pb : parent T r b=s) (pd : parent T r d=s)
    (regular : ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c ∨ v=d)
    (space : ∀ v, let k := (if v=p then 2 else 0)+(if v=s then 2 else 0)
      k ≤ (children T r v).length ∧ (v=p ∨ v=s → (children T r v).length-k≠1)) :
    GracefulAt T r := by
  simp at nd
  have sep (v) (h : v=a ∨ v=b ∨ v=c ∨ v=d) : v≠p ∧ v≠s := by
    have := (regular v).2 h
    have := (space v).1
    split at this <;> split at this <;> grind
  have sa := sep a (by simp); have sb := sep b (by simp)
  have sc := sep c (by simp); have sd := sep d (by simp)
  let res := fun v => (if v=p then 2 else 0)+(if v=s then 2 else 0)+
    (if v=a then 1 else 0)+(if v=b then 1 else 0)+(if v=c then 1 else 0)+(if v=d then 1 else 0)
  let entries (t : Nat) : List (Fin q × List Nat) :=
    [(p,[1,q-1]),(s,[t,q-t]),(a,[t-1]),(b,[q-(t+1)]),(c,[q-(t-1)]),(d,[t+1])]
  let F t := putBlocks (entries t)
  have lengths (t v) : (F t v).length=res v := by
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,res,Nat.reduceAdd]
    omega
  have part (t) : ((List.finRange q).flatMap (F t)).Perm (cycleUsed q t) :=
    putBlocks_perm (entries t)
  have total := (part 0).length_eq
  rw [List.length_flatMap] at total
  simp only [lengths] at total
  change ((List.finRange q).map res).sum=2*4 at total
  have fit (v) : res v≤(children T r v).length ∧ (children T r v).length-res v≠1 := by
    have h := regular v
    have spaceV := space v
    by_cases marked : v=a ∨ v=b ∨ v=c ∨ v=d
    · have ⟨np,ns⟩ := sep v marked
      have one := h.mpr marked
      rcases marked with rfl | rfl | rfl | rfl <;> simp [res,np,ns,one] <;> grind
    · simp only [not_or] at marked
      simp [res,marked]
      by_cases pa' : v=p ∨ v=s
      · exact ⟨spaceV.1,spaceV.2 pa'⟩
      · simp only [not_or] at pa'
        simp [pa',h,marked]
  have acc := capacity_accounting T r res 4 total (fun v => (fit v).1) (fun v => (fit v).2)
  obtain ⟨t,ts,ht,hq,nu,tl,nt,valid⟩ := cycleSupply acc.1 odd
  have sym : ∀ x ∈ cycleUsed q t, 0<x ∧ x<q ∧ q-x∈cycleUsed q t := by
    simp [cycleUsed]; omega
  obtain ⟨fill,zero,len,perm⟩ := fill_prefixes T r odd (cycleUsed q t) nu sym (by simp [cycleUsed])
    ts nt valid (F t) (part t) (by simpa only [lengths] using fun v => (fit v).1)
    (by simpa only [lengths] using fun v => (fit v).2) (by simpa only [lengths,tl] using acc.2.1)
  let marks : List (Fin q × Nat) := [(a,1),(b,t),(c,q-1),(d,q-t)]
  let B v := F t v++fill v
  have belongs (z) (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [B,F,putBlocks,entries,pa,pb,pc,pd] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len perm marks
    (by simp [marks]; grind) (by simp [marks]; omega) belongs
  have ga := fixed (a,1) (by simp [marks]); have gb := fixed (b,t) (by simp [marks])
  have gc := fixed (c,q-1) (by simp [marks]); have gd := fixed (d,q-t) (by simp [marks])
  dsimp only at ga gb gc gd
  let move v := if v=a then b else if v=b then c else if v=c then d else if v=d then a else v
  have inj u v (eq : move u=move v) : u=v := by unfold move at eq; repeat' split at eq <;> grind
  have residue v : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum
    rw [(blocks v).sum_nat]
    change ((g v).val+(F t v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,zero]; simp only [Nat.add_zero,Nat.mod_mod]
    have ab : a≠b := by grind
    have ac : a≠c := by grind
    have ad : a≠d := by grind
    have bc : b≠c := by grind
    have bd : b≠d := by grind
    have cd : c≠d := by grind
    by_cases va : v=a
    · subst v
      simp [move,F,putBlocks,entries,sa,ab,ac,ad,ga,gb,
        show 1+(t-1)=t by omega,Nat.mod_eq_of_lt (by omega : t<q)]
    by_cases vb : v=b
    · subst v
      simp [move,F,putBlocks,entries,sb,va,bc,bd,gb,gc,
        show t+(q-(t+1))=q-1 by omega,Nat.mod_eq_of_lt (by omega : q-1<q)]
    by_cases vc : v=c
    · subst v
      simp [move,F,putBlocks,entries,sc,va,vb,cd,gc,gd,
        show q-1+(q-(t-1))=(q-t)+q by omega,Nat.mod_eq_of_lt (by omega : q-t<q)]
    by_cases vd : v=d
    · subst v
      simp [move,F,putBlocks,entries,sd,va,vb,vc,ga,gd,
        show q-t+(t+1)=1+q by omega,Nat.mod_eq_of_lt (by omega : 1<q)]
    have unmarked : (F t v).sum=(if v=p then q else 0)+(if v=s then q else 0) := by
      have cond (w : Fin q) (xs : List Nat) :
          (if v=w then xs else []).sum=(if v=w then xs.sum else 0) := by split <;> rfl
      simp only [F,putBlocks,entries,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          va,vb,vc,vd,↓reduceIte,List.sum_append_nat,cond,List.sum_cons,List.sum_nil,Nat.add_zero,
          show 1+(q-1)=q by omega,show t+(q-t)=q by omega]
    rw [unmarked]
    simp only [move,va,vb,vc,vd,↓reduceIte]
    split <;> split <;> simp [←Nat.add_assoc,Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v eq; rw [residue,residue] at eq
    exact inj _ _ (hg.2.1 _ _ (Fin.ext eq))
  · rw [residue]; simp [move,nd,hg.1]

end AntimagicTrees
