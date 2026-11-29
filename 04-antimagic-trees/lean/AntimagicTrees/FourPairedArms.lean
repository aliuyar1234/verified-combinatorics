import AntimagicTrees.FourCycle

namespace AntimagicTrees

private def armUsed (q t : Nat) :=
  [1,t+1,q-(t+2),q-1,q-(t+1),t+2,t,q-(2*t),q-t,2*t]

private def armPacking (q t : Nat) (ts : List IndexTriple) : Prop :=
  3≤t ∧ 4*t<q ∧ (armUsed q t).Nodup ∧ ts.length=((q-1)/2-5)/3 ∧
  (ts.flatMap tripleIndices).Nodup ∧ ∀ p ∈ ts, admissible q p=true ∧
    ∀ x ∈ tripleIndices p, x∉armUsed q t ∧ q-x∉armUsed q t

private theorem arm_supply {q} (lo : 13≤q) (odd : q%2=1) : ∃ t ts, armPacking q t ts := by
  by_cases large : 27≤q
  · obtain ⟨alt,ts,len,nd,good⟩ := catalog_packings large odd .mixed
    refine ⟨3,ts,by decide,by omega,by simp [armUsed]; omega,?_,nd,?_⟩
    · simpa [excluded] using len
    · intro p hp
      obtain ⟨ad,avoid⟩ := good p hp
      refine ⟨ad,?_⟩
      intro x hx
      have ne := avoid x hx
      obtain ⟨i,j,k⟩ := p
      simp [admissible] at ad; simp [tripleIndices] at hx; simp [excluded] at ne
      simp [armUsed]; omega
  · by_cases h : q=13
    · subst q; exact ⟨3,[],by unfold armPacking; decide⟩
    by_cases h : q=15
    · subst q; exact ⟨3,[],by unfold armPacking; decide⟩
    by_cases h : q=17
    · subst q; exact ⟨3,[(2,7,8)],by unfold armPacking; decide⟩
    by_cases h : q=19
    · subst q; exact ⟨3,[(2,7,9)],by unfold armPacking; decide⟩
    by_cases h : q=21
    · subst q; exact ⟨3,[(2,7,9)],by unfold armPacking; decide⟩
    by_cases h : q=23
    · subst q; exact ⟨4,[(2,9,11),(3,7,10)],by unfold armPacking; decide⟩
    by_cases h : q=25
    · subst q; exact ⟨3,[(2,9,11),(7,8,10)],by unfold armPacking; decide⟩
    omega

set_option maxHeartbeats 1200000 in
/-- Two equal-length arms begin at p with two unary sites each. Vertex h
absorbs the negatives of p's three prescribed child labels. -/
theorem four_paired_arms {q} (T : FinTree q) (r p h a b c d : Fin q)
    (lo : 13≤q) (odd : q%2=1) (nd : [p,h,a,b,c,d].Nodup) (root : r∉[a,b,c,d])
    (pa : parent T r a=p) (pb : parent T r b=a) (pc : parent T r c=p) (pd : parent T r d=c)
    (width : ∀ v, v=p ∨ v=h → 3≤(children T r v).length ∧ (children T r v).length≠4)
    (arity : ∀ v, (children T r v).length=1 ↔ v∈[a,b,c,d]) : GracefulAt T r := by
  obtain ⟨t,ts,ht,hq,nu,tl,nt,valid⟩ := arm_supply lo odd
  simp at nd root
  let entries : List (Fin q × List Nat) :=
    [(p,[1,t+1,q-(t+2)]),(h,[q-1,q-(t+1),t+2]),(a,[t]),(b,[q-(2*t)]),(c,[q-t]),(d,[2*t])]
  let F := putBlocks entries
  have part : ((List.finRange q).flatMap F).Perm (armUsed q t) := putBlocks_perm entries
  let res v := (if v=p then 3 else 0)+(if v=h then 3 else 0)+(if v=a then 1 else 0)+
    (if v=b then 1 else 0)+(if v=c then 1 else 0)+(if v=d then 1 else 0)
  have lengths v : (F v).length=res v := by
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,res,Nat.reduceAdd]; omega
  have total := part.length_eq
  rw [List.length_flatMap] at total
  simp only [lengths] at total
  change ((List.finRange q).map res).sum=2*5 at total
  have fit v : res v≤(children T r v).length ∧ (children T r v).length-res v≠1 := by
    have av := arity v; simp at av
    have w := width v
    unfold res; repeat' split <;> grind
  have acc := capacity_accounting T r res 5 total (fun v => (fit v).1) (fun v => (fit v).2)
  have sym : ∀ x ∈ armUsed q t, 0<x ∧ x<q ∧ q-x∈armUsed q t := by simp [armUsed]; omega
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd _ nu sym (by simp [armUsed]) ts nt valid
    F part (by simpa only [lengths] using fun v => (fit v).1)
    (by simpa only [lengths] using fun v => (fit v).2) (by simpa only [lengths,tl] using acc.2.1)
  let B v := F v++fill v
  let marks : List (Fin q × Nat) := [(a,1),(b,t),(c,t+1),(d,q-t)]
  have belongs z (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [B,F,entries,putBlocks,pa,pb,pc,pd] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len all marks
    (by simp [marks]; grind) (by simp [marks]; omega) belongs
  have ga := fixed (a,1) (by simp [marks]); have gb := fixed (b,t) (by simp [marks])
  have gc := fixed (c,t+1) (by simp [marks]); have gd := fixed (d,q-t) (by simp [marks])
  dsimp only at ga gb gc gd
  let move v := if v=a then c else if v=b then d else if v=c then a else if v=d then b else v
  have inj u v (eq : move u=move v) : u=v := by unfold move at eq; grind (splits := 16) only
  have H (v) : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum; rw [(blocks v).sum_nat]
    change ((g v).val+(F v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,fz]; simp only [Nat.add_zero,Nat.mod_mod]
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).sum=(if v=w then xs.sum else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.sum_append_nat,cond,List.sum_cons,List.sum_nil,Nat.add_zero,move,
      show 1+(t+1+(q-(t+2)))=q by omega,show q-1+(q-(t+1)+(t+2))=q+q by omega]
    by_cases va : v=a
    · subst v; simp [nd,Ne.symm,ga,gc,show 1+t=t+1 by omega,Nat.mod_eq_of_lt (by omega : t+1<q)] <;> grind
    by_cases vb : v=b
    · subst v; simp [nd,Ne.symm,gb,gd,show t+(q-2*t)=q-t by omega,Nat.mod_eq_of_lt (by omega : q-t<q)] <;> grind
    by_cases vc : v=c
    · subst v; simp [nd,Ne.symm,gc,ga,show t+1+(q-t)=1+q by omega,Nat.mod_eq_of_lt (by omega : 1<q)] <;> grind
    by_cases vd : v=d
    · subst v; simp [nd,Ne.symm,gd,gb,show q-t+2*t=t+q by omega,Nat.mod_eq_of_lt (by omega : t<q)] <;> grind
    simp only [va,vb,vc,vd,↓reduceIte,Nat.add_zero]
    split <;> split <;> simp [←Nat.add_assoc,Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v e; rw [H,H] at e; exact inj u v (hg.2.1 _ _ (Fin.ext e))
  · rw [H]; simp [move,root,hg.1]

end AntimagicTrees
