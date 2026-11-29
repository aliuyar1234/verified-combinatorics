import AntimagicTrees.TreeCases
import AntimagicTrees.ChainSupply

namespace AntimagicTrees

/-- Count the residual slots after any symmetric reservation. At order eleven,
    four reserved labels and one remaining pair rule out an additional twin pair. -/
theorem capacity_accounting {q} (T : FinTree q) (r : Fin q) (reserved : Fin q → Nat) (budget : Nat)
    (size : ((List.finRange q).map reserved).sum=2*budget)
    (fit : ∀ v, reserved v ≤ (children T r v).length)
    (room : ∀ v, (children T r v).length-reserved v ≠ 1) :
    let cap := fun v => (children T r v).length-reserved v
    let nt := ((List.finRange q).map fun v => cap v%2).sum
    2*budget+1≤q ∧ nt/2≤((q-1)/2-budget)/3 ∧
      (q=11 → budget=2 → (∃ w, 0<pairSlots (cap w)) → nt=0) := by
  dsimp only
  let cap := fun v => (children T r v).length-reserved v
  let vs := List.finRange q
  have sizes (xs : List (Fin q)) :
      (xs.map fun v => (children T r v).length).sum=(xs.map reserved).sum+(xs.map cap).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      have := fit v
      simp only [List.map_cons,List.sum_cons,cap] at ih ⊢; omega
  have total := sizes vs
  change (vs.map fun v => (children T r v).length).sum=(vs.map reserved).sum+(vs.map cap).sum at total
  rw [children_total,size] at total
  have counts := slot_counts vs cap (fun v _ => room v)
  change 2*budget+1≤q ∧ (vs.map (fun v => cap v%2)).sum/2 ≤ _ ∧ _
  have := r.isLt
  refine ⟨by omega,by omega,?_⟩
  intro eq eleven
  rintro ⟨w,pos⟩
  have mem : pairSlots (cap w) ∈ vs.map (fun v => pairSlots (cap v)) :=
    List.mem_map.mpr ⟨w,List.mem_finRange w,rfl⟩
  have lower := (List.perm_cons_erase mem).sum_nat
  simp only [List.sum_cons] at lower
  change (vs.map (fun v => cap v%2)).sum=0
  change 0<pairSlots (cap w) at pos
  omega

private def chainEntries {q} (r a b h : Fin q) (c : ChainCore) :=
  [(a,[c.b]),(b,[c.z]),(r,c.block),(h,c.host)]

private theorem cycle_injective {q} (r a b u v : Fin q) (ar : a≠r) (br : b≠r) (ab : a≠b)
    (e : (if u=r then b else if u=a then r else if u=b then a else u)=
      (if v=r then b else if v=a then r else if v=b then a else v)) : u=v := by
  repeat' split at e <;> grind

set_option maxHeartbeats 1200000 in
private theorem chain_installed {q} (T : FinTree q) (r a b h : Fin q)
    (odd : q%2=1) (ar : a≠r) (br : b≠r) (ab : a≠b) (ah : a≠h) (bh : b≠h)
    (parA : parent T r a=r) (parB : parent T r b=a) (mode : Bool)
    (res : Fin q → Nat)
    (spec : ∀ v, res v=(if v=a then 1 else 0)+(if v=b then 1 else 0)+
      (if v=r then if mode then 3 else 2 else 0)+(if v=h then if mode then 3 else 0 else 0))
    (fit : ∀ v, res v≤(children T r v).length)
    (room : ∀ v, (children T r v).length-res v≠1)
    (pair : mode=false → 0<pairSlots ((children T r r).length-res r)) : IsEdgeGraceful T := by
  have lengths (c : ChainCore) (lens : (c.block.length,c.host.length)=
      (if mode then (3,3) else (2,0))) (v) :
      (putBlocks (chainEntries r a b h c) v).length=res v := by
    have cond (w : Fin q) (xs : List Nat) : (if v=w then xs else []).length =
        if v=w then xs.length else 0 := by split <;> rfl
    rw [spec]
    cases mode <;> simp at lens <;>
      simp [chainEntries,putBlocks,cond,lens.1,lens.2,Nat.add_assoc]
  have size (c : ChainCore) (lens : (c.block.length,c.host.length)=(if mode then (3,3) else (2,0))) :
      ((List.finRange q).map res).sum=2*pairBudget (chainShape mode) := by
    have eq := (putBlocks_perm (chainEntries r a b h c)).length_eq
    rw [List.length_flatMap] at eq
    simp only [lengths c lens] at eq
    cases mode <;> simp at lens <;>
      simpa [chainEntries,chainShape,excluded,pairBudget,lens.1,lens.2] using eq
  let dummy := chainCore q mode false
  have dl : (dummy.block.length,dummy.host.length)=if mode then (3,3) else (2,0) := by cases mode <;> rfl
  obtain ⟨fits,bound,exception⟩ := capacity_accounting T r res _ (size dummy dl) fit room
  obtain ⟨c,ts,ok,tl,nd,valid⟩ := chain_supply q odd mode fits
  obtain ⟨ndu,sym,mem,ne,z1,z2,zr,zh,lens⟩ := ok
  let F := putBlocks (chainEntries r a b h c)
  have fl (v) : (F v).length=res v := lengths c lens v
  have part : ((List.finRange q).flatMap F).Perm c.used := by
    simpa [F,chainEntries,ChainCore.used,List.append_assoc] using putBlocks_perm (chainEntries r a b h c)
  have count : (((List.finRange q).map fun v => ((children T r v).length-(F v).length)%2).sum)/2 ≤ ts.length := by
    simp only [fl,tl,chainMax]
    by_cases bad : q=11 ∧ mode=false
    · have hz := exception bad.1 (by simp [bad.2,chainShape,pairBudget,excluded]) ⟨r,pair bad.2⟩
      simp [bad,hz]
    · simp [bad,bound]
  have even : c.used.length%2=0 := by cases mode <;> simp at lens <;> simp [ChainCore.used,lens.1,lens.2]
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd c.used ndu sym even ts nd valid F part
    (fun v => by rw [fl]; exact fit v) (fun v => by rw [fl]; exact room v) count
  let B := fun v => F v++fill v
  have rootMem : c.a ∈ B (parent T r a) := by
    simp [B,F,putBlocks,chainEntries,parA,mem]
  have topMem : c.b ∈ B (parent T r b) := by simp [B,F,putBlocks,chainEntries,parB]
  obtain ⟨g,hg,ga,gb,gs⟩ := realize_two_values T r a b ar br ab _ _ ne B len all rootMem topMem
  let move (v : Fin q) := if v=r then b else if v=a then r else if v=b then a else v
  have inj (u v) (e : move u=move v) : u=v := cycle_injective r a b u v ar br ab e
  have residue (v) : rootedSum T r g v%q=(g (move v)).val := by
    rw [gs]
    by_cases vr : v=r
    · subst v
      have root : (F r).sum%q=c.b := by
        have hh : (if r=h then c.host else []).sum%q=0 := by split <;> simp_all
        have eq : F r=c.block++(if r=h then c.host else []) := by
          simp [F,chainEntries,putBlocks,Ne.symm ar,Ne.symm br]
        rw [eq,List.sum_append_nat,Nat.add_mod,zr,hh,Nat.add_zero,←gb,Nat.mod_eq_of_lt (g b).isLt]
      change ((g r).val+(F r++fill r).sum)%q=(g (move r)).val
      rw [hg.1,Nat.zero_add,List.sum_append_nat,Nat.add_mod,root,fz,Nat.add_zero,← gb,
        Nat.mod_eq_of_lt (g b).isLt]
      simp [move]
    · by_cases va : v=a
      · subst v
        have fa : F a=[c.b] := by simp [F,putBlocks,chainEntries,ab,ar,ah]
        simp only [move,ar,↓reduceIte,ga,hg.1,B,List.sum_append_nat,fa,List.sum_cons,List.sum_nil,Nat.add_zero]
        rw [←Nat.add_assoc,Nat.add_mod,z1,fz]; simp
      · by_cases vb : v=b
        · subst v
          have fb : F b=[c.z] := by simp [F,putBlocks,chainEntries,Ne.symm ab,br,bh]
          simp only [move,br,Ne.symm ab,↓reduceIte,gb,ga,B,List.sum_append_nat,fb,List.sum_cons,List.sum_nil,Nat.add_zero]
          rw [←Nat.add_assoc,Nat.add_mod,z2,fz]; simp [←ga,Nat.mod_eq_of_lt (g a).isLt]
        · have bottom : (F v).sum%q=0 := by
            have eq : F v=if v=h then c.host else [] := by simp [F,chainEntries,putBlocks,va,vb,vr]
            rw [eq]; split <;> simp_all
          simp [B,move,vr,va,vb,Nat.add_mod,bottom,fz,Nat.mod_eq_of_lt (g v).isLt]
  exact (edgeGraceful_iff_rooted T r).2 ⟨g,hg,fun u v e => inj u v (hg.2.1 _ _ (Fin.ext
    (by rwa [←residue,←residue])))⟩

theorem edgeGraceful_adjacent_at_root {q} (T : FinTree q) (r a b : Fin q) (odd : q%2=1)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (pa : parent T r a=r) (pb : parent T r b=a)
    (root : 3≤(children T r r).length) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1)
    (ordinary : ∀ v, v≠a → v≠b → (children T r v).length≠1) : IsEdgeGraceful T := by
  let cc := fun v => (children T r v).length
  change 3≤cc r at root; change cc a=1 at aa; change cc b=1 at bb
  change ∀ v, v≠a → v≠b → cc v≠1 at ordinary
  by_cases even : cc r%2=0
  · let R := fun v => (if v=a then 1 else 0)+(if v=b then 1 else 0)+(if v=r then 2 else 0)
    apply chain_installed T r a b r odd ar br ab ar br pa pb false R (by intro v; simp [R])
    · intro v; change R v ≤ cc v; unfold R; grind
    · intro v; change cc v-R v≠1; unfold R; grind
    · intro _; change 0<pairSlots (cc r-R r); simp [R,pairSlots,Ne.symm ar,Ne.symm br]; omega
  · have oddRoot : cc r%2=1 := by omega
    obtain ⟨h,ha,hb,hr,ho⟩ := other_odd T r a b r odd ab ar br (by change cc a%2=1; omega)
      (by change cc b%2=1; omega) oddRoot
    change cc h%2=1 at ho
    let R := fun v => (if v=a then 1 else 0)+(if v=b then 1 else 0)+
      (if v=r then 3 else 0)+(if v=h then 3 else 0)
    apply chain_installed T r a b h odd ar br ab (Ne.symm ha) (Ne.symm hb) pa pb true
      R (by intro v; rfl)
    · intro v; change R v≤cc v; unfold R; grind
    · intro v; change cc v-R v≠1; unfold R; grind
    · simp

end AntimagicTrees
