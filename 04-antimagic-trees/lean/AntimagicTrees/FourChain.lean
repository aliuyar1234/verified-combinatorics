import AntimagicTrees.FourCycle

namespace AntimagicTrees

private def chainFourEntries {q} (p a b c d : Fin q) : List (Fin q × List Nat) :=
  [(p,[3,q-3]),(a,[q-1]),(b,[2]),(c,[1]),(d,[q-2])]

set_option maxHeartbeats 850000 in
private theorem chain_four_finish {q} (T : FinTree q) (r p a b c d : Fin q) (size : 7≤q)
    (nd : [r,a,b,c,d].Nodup) (outside : p∉[a,b,c,d])
    (pa : parent T r a=p) (pb : parent T r b=a) (pc : parent T r c=b) (pd : parent T r d=c)
    (fill : Fin q → List Nat) (fz : ∀ v, (fill v).sum%q=0)
    (len : ∀ v, (children T r v).length=(putBlocks (chainFourEntries p a b c d) v++fill v).length)
    (all : ((List.finRange q).flatMap (fun v => putBlocks (chainFourEntries p a b c d) v++fill v)).Perm
      ((List.range (q-1)).map (·+1))) : GracefulAt T r := by
  simp at nd outside
  let entries : List (Fin q × List Nat) := [(p,[3,q-3]),(a,[q-1]),(b,[2]),(c,[1]),(d,[q-2])]
  let F := putBlocks entries
  let marks : List (Fin q × Nat) := [(a,3),(b,q-1),(c,2),(d,1)]
  let B v := F v++fill v
  have belongs y (hy : y∈marks) : y.1≠r ∧ y.2∈B (parent T r y.1) := by
    simp [marks] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [B,F,entries,putBlocks,pa,pb,pc,pd] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len all marks (by simp [marks]; grind)
    (by simp [marks]; omega) belongs
  have ga := fixed (a,3) (by simp [marks]); have gb := fixed (b,q-1) (by simp [marks])
  have gc := fixed (c,2) (by simp [marks]); have gd := fixed (d,1) (by simp [marks])
  dsimp only at ga gb gc gd
  let move v := if v=a then c else if v=b then d else if v=c then a else if v=d then b else v
  have inj u v (eq : move u=move v) : u=v := by
    unfold move at eq
    grind (splits := 16) only
  have evaluate v : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum; rw [(blocks v).sum_nat]
    change ((g v).val+(F v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,fz]; simp only [Nat.add_zero,Nat.mod_mod]
    have ab : a≠b := by grind
    have ac : a≠c := by grind
    have ad : a≠d := by grind
    have bc : b≠c := by grind
    have bd : b≠d := by grind
    have cd : c≠d := by grind
    by_cases va : v=a
    · subst v; simp [move,F,entries,putBlocks,Ne.symm outside.1,ab,ac,ad,ga,gc,
        show 3+(q-1)=2+q by omega,Nat.mod_eq_of_lt (by omega : 2<q)]
    by_cases vb : v=b
    · subst v; simp [move,F,entries,putBlocks,Ne.symm outside.2.1,va,bc,bd,gb,gd,
        show q-1+2=1+q by omega,Nat.mod_eq_of_lt (by omega : 1<q)]
    by_cases vc : v=c
    · subst v; simp [move,F,entries,putBlocks,Ne.symm outside.2.2.1,va,vb,cd,gc,ga,
        Nat.mod_eq_of_lt (by omega : 3<q)]
    by_cases vd : v=d
    · subst v; simp [move,F,entries,putBlocks,Ne.symm outside.2.2.2,va,vb,vc,gd,gb,
        show 1+(q-2)=q-1 by omega,Nat.mod_eq_of_lt (by omega : q-1<q)]
    have rest : (F v).sum=(if v=p then q else 0) := by
      simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,va,vb,vc,vd,↓reduceIte,
        List.append_nil]
      split <;> simp <;> omega
    rw [rest]; simp only [move,va,vb,vc,vd,↓reduceIte]
    split <;> simp [Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v e; rw [evaluate,evaluate] at e; exact inj _ _ (hg.2.1 _ _ (Fin.ext e))
  · rw [evaluate]; simp [move,nd,hg.1]

set_option maxHeartbeats 850000 in
/-- Four consecutive unary sites. Every other child block splits into pairs. -/
theorem odd_four_chain_even_blocks {q} (T : FinTree q) (r p a b c d : Fin q) (odd : q%2=1)
    (nd : [r,a,b,c,d].Nodup) (outside : p∉[a,b,c,d])
    (pa : parent T r a=p) (pb : parent T r b=a) (pc : parent T r c=b) (pd : parent T r d=c)
    (arity : ∀ v, if v∈[a,b,c,d] then (children T r v).length=1 else (children T r v).length%2=0) :
    GracefulAt T r := by
  simp at nd outside
  have ca := (member_child T r p a).2 ⟨by grind,pa⟩
  have positive := List.length_pos_of_mem ca
  have ep := arity p; simp [outside] at ep
  let used := [3,q-3,q-1,2,1,q-2]
  let entries : List (Fin q × List Nat) :=
    [(p,[3,q-3]),(a,[q-1]),(b,[2]),(c,[1]),(d,[q-2])]
  let F := putBlocks entries
  have part : ((List.finRange q).flatMap F).Perm used := putBlocks_perm entries
  have fit (v) : (F v).length≤(children T r v).length ∧
      ((children T r v).length-(F v).length)%2=0 := by
    have av := arity v; simp only [List.mem_cons,List.mem_nil_iff,or_false] at av
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,Nat.reduceAdd]
    repeat' split <;> grind
  have sz := part.length_eq; rw [List.length_flatMap] at sz
  change ((List.finRange q).map fun v => (F v).length).sum=2*3 at sz
  have size := (capacity_accounting T r _ 3 sz (fun v => (fit v).1)
    (fun v e => by have := (fit v).2; rw [e] at this; contradiction)).1
  have sym : ∀ x ∈ used, 0<x ∧ x<q ∧ q-x∈used := by simp [used]; omega
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd used (by simp [used]; omega) sym
    (by simp [used]) [] (by simp) (by simp) F part (fun v => (fit v).1)
    (fun v e => by have := (fit v).2; rw [e] at this; contradiction)
    (by simp [fun v => (fit v).2,List.map_const',List.sum_replicate_nat])
  exact chain_four_finish T r p a b c d size (by simpa using nd) (by simpa using outside)
    pa pb pc pd fill fz len all



private def chainFourSupply (q : Nat) (ts : List IndexTriple) : Prop :=
  (q/2-4)/3≤ts.length ∧ (ts.flatMap tripleIndices).Nodup ∧
  ∀ z ∈ ts, admissible q z=true ∧ ∀ i ∈ tripleIndices z, 4≤i ∧ 2*i<q

private theorem chain_four_supply {q} (lo : 9≤q) (odd : q%2=1) :
    ∃ ts, chainFourSupply q ts := by
  by_cases big : 301<q
  · let m := (q/2-4)/3
    have hm : 20≤m := by dsimp [m]; omega
    obtain ⟨ts,len,nd,good⟩ := langford_window (largeLangford 4 m (by decide) (by decide) hm)
      (by decide) (by omega)
    refine ⟨ts,by omega,nd,?_⟩
    intro z hz
    obtain ⟨a,b,c⟩ := z
    obtain ⟨ab,bc,cd,eq,inside⟩ := good _ hz
    have hook : langfordHook 4 m≤1 := by unfold langfordHook; split <;> decide
    have bound i (hi : i∈tripleIndices (a,b,c)) : 4≤i ∧ 2*i<q := by
      have h := inside i hi; unfold inWindow at h; dsimp [m] at h hook; omega
    have := bound c (by simp [tripleIndices])
    dsimp only at ab bc cd eq
    exact ⟨by simp [admissible]; omega,bound⟩
  by_cases mid : 27≤q
  · obtain ⟨ts,pack⟩ := finite_primary_packings q mid (by omega) odd .fromFour
    obtain ⟨len,nd,good⟩ := primary_packs_catalog (sh:=.threePairs) mid pack
    refine ⟨ts,by simp [excluded] at len; omega,nd,?_⟩
    intro z hz
    obtain ⟨ad,avoid⟩ := good z hz
    refine ⟨ad,?_⟩
    intro i hi
    have ne := avoid i hi
    obtain ⟨a,b,c⟩ := z
    simp [excluded] at ne; simp [admissible] at ad; simp [tripleIndices] at hi; omega
  by_cases h : q=9
  · subst q; exact ⟨[],by unfold chainFourSupply; decide⟩
  by_cases h : q=11
  · subst q; exact ⟨[],by unfold chainFourSupply; decide⟩
  by_cases h : q=13
  · subst q; exact ⟨[],by unfold chainFourSupply; decide⟩
  by_cases h : q=15
  · subst q; exact ⟨[(4, 5, 6)],by unfold chainFourSupply; decide⟩
  by_cases h : q=17
  · subst q; exact ⟨[(4, 5, 8)],by unfold chainFourSupply; decide⟩
  by_cases h : q=19
  · subst q; exact ⟨[(4, 7, 8)],by unfold chainFourSupply; decide⟩
  by_cases h : q=21
  · subst q; exact ⟨[(4, 8, 9), (5, 6, 10)],by unfold chainFourSupply; decide⟩
  by_cases h : q=23
  · subst q; exact ⟨[(4, 7, 11), (5, 8, 10)],by unfold chainFourSupply; decide⟩
  by_cases h : q=25
  · subst q; exact ⟨[(4, 7, 11), (5, 8, 12)],by unfold chainFourSupply; decide⟩
  omega

set_option maxHeartbeats 650000 in
/-- An even branch root supplies one spare pair. The parent of the first site
needs room for an opposite pair, with no single residual slot. -/
theorem four_chain_even_branch {q} (T : FinTree q) (r p a b c d : Fin q) (odd : q%2=1)
    (nd : [r,a,b,c,d].Nodup) (outside : p∉[a,b,c,d])
    (pa : parent T r a=p) (pb : parent T r b=a) (pc : parent T r c=b) (pd : parent T r d=c)
    (arity : ∀ v, (children T r v).length=1 ↔ v∈[a,b,c,d])
    (cp : 2≤(children T r p).length ∧ (children T r p).length≠3)
    (cr : 4≤(children T r r).length ∧ (children T r r).length%2=0) : GracefulAt T r := by
  let F := putBlocks (chainFourEntries p a b c d)
  let used := [3,q-3,q-1,2,1,q-2]
  have part : ((List.finRange q).flatMap F).Perm used := putBlocks_perm _
  let extra := putBlocks [(r,[0,0])]
  have ex v : (extra v).length=(if v=r then 2 else 0) := by by_cases e : v=r <;> simp [extra,putBlocks,e]
  let res v := (F v).length+(extra v).length
  have total : ((List.finRange q).map res).sum=2*4 := by
    have perm := (collect_appends (List.finRange q) F extra).trans (part.append (putBlocks_perm [(r,[0,0])]))
    have len := perm.length_eq
    rw [List.length_flatMap] at len
    simpa [res,used] using len
  have widths v : (F v).length=(if v=p then 2 else 0)+(if v=a then 1 else 0)+(if v=b then 1 else 0)+
      (if v=c then 1 else 0)+(if v=d then 1 else 0) := by
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,chainFourEntries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,Nat.reduceAdd]; omega
  have hn := nd; have ho := outside; simp at hn ho
  have fit v : res v≤(children T r v).length ∧ (children T r v).length-res v≠1 ∧
      (children T r v).length-(F v).length≠1 := by
    have av := arity v; simp at av
    simp only [res,ex,widths]; repeat' split <;> grind
  have acc := capacity_accounting T r res 4 total (fun v => (fit v).1) (fun v => (fit v).2.1)
  obtain ⟨ts,len,nt,good⟩ := chain_four_supply acc.1 odd
  have parity v : ((children T r v).length-(F v).length)%2=((children T r v).length-res v)%2 := by
    have h := (fit v).1
    by_cases vr : v=r <;> simp only [res,ex,vr,↓reduceIte,Nat.add_zero] at h ⊢ <;> omega
  have sym : ∀ x ∈ used, 0<x ∧ x<q ∧ q-x∈used := by simp [used]; omega
  have avoid z (hz : z∈ts) : admissible q z=true ∧ ∀ i∈tripleIndices z, i∉used ∧ q-i∉used := by
    refine ⟨(good z hz).1,?_⟩
    intro i hi; have := (good z hz).2 i hi; simp [used]; omega
  obtain ⟨fill,fz,sz,all⟩ := fill_prefixes T r odd used (by simp [used]; omega) sym (by simp [used])
    ts nt avoid F part (fun v => by have := (fit v).1; dsimp [res] at this; omega) (fun v => (fit v).2.2)
    (by simp only [parity]; exact Nat.le_trans acc.2.1 (by omega))
  exact chain_four_finish T r p a b c d (by omega) nd outside pa pb pc pd fill fz sz all

end AntimagicTrees
