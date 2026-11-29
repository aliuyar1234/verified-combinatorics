import AntimagicTrees.FourCycle

namespace AntimagicTrees

set_option maxHeartbeats 1500000 in
/-- The root participates in a permutation with three unary vertices. Vertex b
is either a sibling or a child of a. The zero residue moves to c. -/
theorem four_root_move {q} (T : FinTree q) (r a b c s : Fin q) (chain : Bool)
    (odd : q%2=1) (nd : [r,a,b,c,s].Nodup)
    (pa : parent T r a=r) (pb : parent T r b=if chain then a else r)
    (pc : parent T r c=s) (root : (children T r r).length=2)
    (host : 3≤(children T r s).length ∧ (children T r s).length≠4)
    (unary : ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c) :
    GracefulAt T c := by
  simp at nd
  let entries (t : Nat) : List (Fin q × List Nat) :=
    [(r,[1,if chain then t-1 else t]),(a,[if chain then t else t-1]),
     (b,[q-(t-1)]),(c,[q-(t+1)]),(s,[t+1,q-1,q-t])]
  let F t := putBlocks (entries t)
  let res v := (if v=r then 2 else 0)+(if v=a then 1 else 0)+(if v=b then 1 else 0)+
    (if v=c then 1 else 0)+(if v=s then 3 else 0)
  have lengths t v : (F t v).length=res v := by
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,res,Nat.reduceAdd]; omega
  have part t : ((List.finRange q).flatMap (F t)).Perm (cycleUsed q t) := by
    apply (putBlocks_perm (entries t)).trans
    let values := [1,q-1,t,q-t,t-1,q-(t+1),q-(t-1),t+1]
    cases chain
    · exact (show [0,2,4,6,5,7,1,3].Perm [0,1,2,3,4,5,6,7] by decide).map (fun i => values[i]!)
    · exact (show [0,4,2,6,5,7,1,3].Perm [0,1,2,3,4,5,6,7] by decide).map (fun i => values[i]!)
  have total := (part 0).length_eq
  rw [List.length_flatMap] at total
  simp only [lengths] at total
  change ((List.finRange q).map res).sum=2*4 at total
  have fit v : res v≤(children T r v).length ∧ (children T r v).length-res v≠1 := by
    have uv := unary v
    unfold res; repeat' split <;> grind
  have acc := capacity_accounting T r res 4 total (fun v => (fit v).1) (fun v => (fit v).2)
  obtain ⟨t,ts,ht,hq,nu,tl,nt,valid⟩ := cycleSupply acc.1 odd
  have sym : ∀ x ∈ cycleUsed q t, 0<x ∧ x<q ∧ q-x∈cycleUsed q t := by simp [cycleUsed]; omega
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd _ nu sym (by simp [cycleUsed]) ts nt valid
    (F t) (part t) (by simpa only [lengths] using fun v => (fit v).1)
    (by simpa only [lengths] using fun v => (fit v).2) (by simpa only [lengths,tl] using acc.2.1)
  let B v := F t v++fill v
  let marks : List (Fin q × Nat) := [(a,1),(b,t),(c,t+1)]
  have belongs z (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl <;> cases chain <;> simp [B,F,entries,putBlocks,pa,pb,pc] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len all marks
    (by simp [marks]; grind) (by simp [marks]; omega) belongs
  have ga := fixed (a,1) (by simp [marks]); have gb := fixed (b,t) (by simp [marks])
  have gc := fixed (c,t+1) (by simp [marks]); dsimp only at ga gb gc
  let move v := if v=r then (if chain then b else c) else if v=a then (if chain then c else b)
    else if v=b then a else if v=c then r else v
  have inj u v (eq : move u=move v) : u=v := by
    by_cases on : chain=true <;> simp only [move,on,↓reduceIte] at eq <;> grind (splits := 16) only
  have H (v) : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum; rw [(blocks v).sum_nat]
    change ((g v).val+(F t v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,fz]
    simp only [Nat.add_zero,Nat.mod_mod]
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).sum=(if v=w then xs.sum else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.sum_append_nat,cond,List.sum_cons,List.sum_nil,Nat.add_zero,move]
    have hT : t<q := by omega
    have hC : t+1<q := by omega
    have E : t+1+(q-1+(q-t))=q+q := by omega
    have G : t+(q-(t-1))=1+q := by omega
    have N : t+1+(q-(t+1))=q := by omega
    have I : 1+(t-1)=t := by omega
    have J : 1+t=t+1 := by omega
    have h1 : 1<q := by omega
    by_cases vr : v=r
    · subst v; by_cases on : chain=true <;> simp [nd,Ne.symm,on,hg.1,gb,gc,I,J,Nat.mod_eq_of_lt hT,Nat.mod_eq_of_lt hC]
    by_cases va : v=a
    · subst v; by_cases on : chain=true <;> simp [nd,Ne.symm,on,ga,gb,gc,I,J,Nat.mod_eq_of_lt hT,Nat.mod_eq_of_lt hC]
    by_cases vb : v=b
    · subst v; simp [nd,Ne.symm,gb,ga,G,Nat.mod_eq_of_lt h1]
    by_cases vc : v=c
    · subst v; simp [nd,Ne.symm,gc,hg.1,N]
    simp only [vr,va,vb,vc,↓reduceIte,Nat.zero_add,E]
    split <;> simp [←Nat.add_assoc,Nat.mod_eq_of_lt (g v).isLt]
  let f := edgeLabels T r g
  have sums v : vertexSum T f v=rootedSum T r g v :=
    rootedSum_agrees T r v g f hg.1 (fun w hw => edgeLabels_parent T r w g hw)
  refine ⟨f,edgeLabels_valid T r hg,fun u v e => inj u v (hg.2.1 _ _ (Fin.ext ?_)),?_⟩
  · rwa [←H,←H,←sums,←sums]
  · rw [sums,H]; simpa [move,show c≠r by grind,show c≠a by grind,show c≠b by grind] using hg.1

end AntimagicTrees
