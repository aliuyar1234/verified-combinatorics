import AntimagicTrees.FourCycle
import AntimagicTrees.ThreeSiblingSupply

namespace AntimagicTrees

private theorem supply {q : Nat} (lo : 13≤q) (odd : q%2=1) :
    ∃ i j ts, siblingPacking q i j ts := by
  by_cases small : q<133
  · exact sibling_small lo small odd
  let m := (q/2-6)/3
  have big : 20≤m := by dsimp [m]; omega
  obtain ⟨ts,sz,nd,valid⟩ := langford_window
    (largeLangford 6 m (by decide) (by decide) big) (by decide) (by omega)
  refine ⟨1,4,ts,by decide,by decide,by omega,?_,sz,nd,?_⟩
  · simp [siblingUsed]; omega
  · intro t ht
    obtain ⟨i,j,k⟩ := t
    obtain ⟨pos,ij,jk,add,bounds⟩ := valid _ ht
    have hook : langfordHook 6 m ≤ 1 := by unfold langfordHook; split <;> decide
    have bound x (hx : x∈tripleIndices (i,j,k)) : 6≤x ∧ 2*x<q := by
      have := bounds x hx; unfold inWindow at this; dsimp [m] at *; omega
    have upper := bound k (by simp [tripleIndices])
    refine ⟨by simp [admissible] at *; omega,?_⟩
    intro x hx; have := bound x hx; simp [siblingUsed]; omega

set_option maxHeartbeats 800000 in
/-- The root's spare pair pays for the possible hook in the residual Langford window. -/
theorem three_siblings_four_slots {q} (T : FinTree q) (r p a b c : Fin q) (odd : q%2=1)
    (nd : [r,p,a,b,c].Nodup)
    (pa : parent T r a=p) (pb : parent T r b=p) (pc : parent T r c=p)
    (root : (children T r r).length=2) (width : (children T r p).length=4)
    (regular : ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c) :
    GracefulAt T r := by
  simp at nd
  have ua := (regular a).2 (by simp); have ub := (regular b).2 (by simp)
  have uc := (regular c).2 (by simp)
  obtain ⟨h,ha,hb,hc,ho⟩ := other_odd T r a b c odd (by grind) (by grind) (by grind)
    (by simp [ua]) (by simp [ub]) (by simp [uc])
  have hr : h≠r := by intro e; subst h; omega
  have hp : h≠p := by intro e; subst h; omega
  have hw : 3≤(children T r h).length := by have := regular h; omega
  let F (i j : Nat) := putBlocks [(p,[i,q-i,j,q-j]),(a,[q-2*i]),(b,[i+j]),
    (c,[q-(j-i)]),(h,[2*i,q-(i+j),j-i])]
  let res v := (if v=p then 4 else 0)+(if v=a then 1 else 0)+(if v=b then 1 else 0)+
    (if v=c then 1 else 0)+(if v=h then 3 else 0)
  have part i j : ((List.finRange q).flatMap (F i j)).Perm (siblingUsed q i j) :=
    putBlocks_perm _
  have lengths i j v : (F i j v).length=res v := by
    have cond (w : Fin q) (xs : List Nat) :
        (if v=w then xs else []).length=(if v=w then xs.length else 0) := by split <;> rfl
    simp only [F,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      cond,List.length_cons,List.length_nil,Nat.reduceAdd,res]; omega
  let reserve v := res v+(if v=r then 2 else 0)
  have total : ((List.finRange q).map reserve).sum=2*6 := by
    let xs : List (Fin q × List Nat) := [(p,[0,0,0,0]),(a,[0]),(b,[0]),(c,[0]),(h,[0,0,0]),(r,[0,0])]
    have size v : (putBlocks xs v).length=reserve v := by
      have cond (w : Fin q) (ys : List Nat) :
          (if v=w then ys else []).length=(if v=w then ys.length else 0) := by split <;> rfl
      simp only [xs,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
        cond,List.length_cons,List.length_nil,Nat.reduceAdd,reserve,res]; omega
    have e := (putBlocks_perm xs).length_eq
    rw [List.length_flatMap] at e
    change ((List.finRange q).map fun v => (putBlocks xs v).length).sum=12 at e
    simpa only [size] using e
  have atRoot : res r=0 := by simp [res,nd,Ne.symm hr]
  have fit v : res v≤(children T r v).length ∧ (children T r v).length-res v≠1 := by
    have := regular v
    unfold res; repeat' split <;> grind
  have fit' v : reserve v≤(children T r v).length ∧ (children T r v).length-reserve v≠1 := by
    by_cases vr : v=r
    · subst v; simp [reserve,atRoot,root]
    · simpa [reserve,vr] using fit v
  have acc := capacity_accounting T r reserve 6 total (fun v => (fit' v).1) (fun v => (fit' v).2)
  obtain ⟨i,j,ts,ip,ij,big,nu,tl,nt,valid⟩ := supply acc.1 odd
  have parity v : ((children T r v).length-res v)%2=((children T r v).length-reserve v)%2 := by
    by_cases vr : v=r
    · subst v; simp [root,atRoot,reserve]
    · simp [reserve,vr]
  have sym : ∀ x ∈ siblingUsed q i j, 0<x ∧ x<q ∧ q-x∈siblingUsed q i j := by
    simp [siblingUsed]; omega
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd _ nu sym (by simp [siblingUsed])
    ts nt valid (F i j) (part i j) (by simpa only [lengths] using fun v => (fit v).1)
    (by simpa only [lengths] using fun v => (fit v).2)
    (by simp only [lengths,parity,tl]; have e : (q-1)/2=q/2 := by omega
        simpa only [e] using acc.2.1)
  let B v := F i j v++fill v
  let marks : List (Fin q × Nat) := [(a,i),(b,q-i),(c,j)]
  have belongs z (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl <;> simp [B,F,putBlocks,pa,pb,pc] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len all marks (by simp [marks]; grind)
    (by simp [marks]; omega) belongs
  have ga := fixed (a,i) (by simp [marks]); have gb := fixed (b,q-i) (by simp [marks])
  have gc := fixed (c,j) (by simp [marks]); dsimp only at ga gb gc
  let move v := if v=a then b else if v=b then c else if v=c then a else v
  have inj u v (eq : move u=move v) : u=v := by unfold move at eq; repeat' split at eq <;> grind
  have residue v : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum; rw [(blocks v).sum_nat]
    change ((g v).val+(F i j v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,fz]; simp only [Nat.add_zero,Nat.mod_mod]
    have ab : a≠b := by grind
    have ac : a≠c := by grind
    have bc : b≠c := by grind
    by_cases va : v=a
    · subst v; simp [move,F,putBlocks,Ne.symm nd.2.1.1,Ne.symm ha,ab,ac,ga,gb,
        show i+(q-2*i)=q-i by omega,Nat.mod_eq_of_lt (by omega : q-i<q)]
    by_cases vb : v=b
    · subst v; simp [move,F,putBlocks,Ne.symm nd.2.1.2.1,Ne.symm hb,va,bc,gb,gc,
        show q-i+(i+j)=j+q by omega,Nat.mod_eq_of_lt (by omega : j<q)]
    by_cases vc : v=c
    · subst v; simp [move,F,putBlocks,Ne.symm nd.2.1.2.2,Ne.symm hc,va,vb,gc,ga,
        show j+(q-(j-i))=i+q by omega,Nat.mod_eq_of_lt (by omega : i<q)]
    have sums : (F i j v).sum=(if v=p then q+q else 0)+(if v=h then q else 0) := by
      have cond (w : Fin q) (ys : List Nat) :
          (if v=w then ys else []).sum=(if v=w then ys.sum else 0) := by split <;> rfl
      simp only [F,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,va,vb,vc,
        ↓reduceIte,List.sum_append_nat,cond,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,
        show i+(q-i+(j+(q-j)))=q+q by omega, show 2*i+(q-(i+j)+(j-i))=q by omega]
    rw [sums]; simp only [move,va,vb,vc,↓reduceIte]
    split <;> split <;> simp [←Nat.add_assoc,Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v eq; rw [residue,residue] at eq; exact inj _ _ (hg.2.1 _ _ (Fin.ext eq))
  · rw [residue]; simp [move,nd,hg.1]

end AntimagicTrees
