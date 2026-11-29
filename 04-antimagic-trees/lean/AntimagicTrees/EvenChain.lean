import AntimagicTrees.MaxSwap

namespace AntimagicTrees

private theorem sum_if_one {n} (v : Fin n) (k : Nat) :
    ((List.finRange n).map fun w => if w=v then k else 0).sum=k := by
  have eq := ((List.perm_cons_erase (List.mem_finRange v)).map fun w => if w=v then k else 0).sum_nat
  have zero (w) (hw : w ∈ (List.finRange n).erase v) : (if w=v then k else 0)=0 := by
    have ne : w≠v := fun e => (List.nodup_finRange _).not_mem_erase (e ▸ hw)
    simp [ne]
  simpa [List.map_congr_left zero,List.map_const',List.sum_replicate_nat] using eq

private theorem sum_add_map {α} (xs : List α) (f g : α → Nat) :
    (xs.map fun w => f w+g w).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih => simp only [List.map_cons,List.sum_cons]; omega

theorem even_chain_three {q} (T : FinTree (q+1)) (odd : q%2=1) (r a b c : Fin (q+1))
    (distinct : [a,b,c].Nodup) (names : ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c)
    (root : 3≤T.deg r) (first : children T r a=[b]) (second : children T r b=[c]) : IsAntimagic T := by
  have hnd := distinct; simp at hnd
  obtain ⟨⟨ab,ac⟩,bc⟩ := hnd
  have dr := names r
  have cr : c≠r := by grind
  have br : b≠r := by grind
  have rc : r≠a := by grind
  let raw := fun v => (children T r v).length
  have ones (v) : raw v=1 ↔ v=a ∨ v=b ∨ v=c := by
    have h := degree_children T r v
    change T.deg v=raw v+_ at h
    have ne := names v
    by_cases e : v=r
    · subst v; simp at h; grind
    · simp [e] at h; omega
  let rawCut := fun v => if v=a then 0 else raw v
  let cap := fun v => if v=b then 2 else if v=c then 0 else rawCut v
  have relation (v) : cap v+(if v=c then 1 else 0)=rawCut v+(if v=b then 1 else 0) := by
    have ob := (ones b).2 (.inr (.inl rfl)); have oc := (ones c).2 (.inr (.inr rfl))
    by_cases vb : v=b <;> by_cases vc : v=c <;> simp_all [cap,rawCut,Ne.symm] <;> exact ((ones c).2 (.inr (.inr rfl))).symm
  have sum := congrArg List.sum (List.map_congr_left (l:=List.finRange (q+1)) (fun v _ => relation v))
  rw [sum_add_map,sum_add_map,sum_if_one,sum_if_one] at sum
  have total := cap_cut_total T r a (by simp [first])
  change ((List.finRange _).map rawCut).sum=q-1 at total
  have room (v) (_ : v∈List.finRange (q+1)) : cap v≠1 := by
    have e := ones v
    by_cases vb : v=b <;> by_cases vc : v=c <;> by_cases va : v=a <;> simp_all [cap,rawCut]
  let vs := List.finRange (q+1)
  obtain ⟨B,perm,ok⟩ := plain_zero_blocks vs (List.nodup_finRange _) q odd cap room (by dsimp [vs]; omega)
  have sz v := ok v (List.mem_finRange v)
  have bl : (B b).length=2 := by simp [(sz b).1,cap]
  obtain ⟨x,y,xy⟩ : ∃ x y, B b=[x,y] := by
    cases h : B b with
    | nil => simp_all
    | cons x xs =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have nil : ys=[] := by apply List.length_eq_zero_iff.mp; rw [h] at bl; simp only [List.length_cons] at bl; omega
        exact ⟨x,y,by simp [nil]⟩
  have ba : B a=[] := List.length_eq_zero_iff.mp (by simp [(sz a).1,cap,rawCut,ab,ac])
  have cc : B c=[] := List.length_eq_zero_iff.mp (by simp [(sz c).1,cap,Ne.symm bc])
  let D := fun v => if v=b then [] else B v
  let ordinary := fun v => D v++putBlocks [(b,[x]),(c,[y])] v
  let X := fun v => ordinary v++(if v=a then [q] else [])
  have orig (v) : B v=D v++putBlocks [(b,[x,y])] v := by
    by_cases vb : v=b <;> simp [D,putBlocks,vb,xy]
  have pmOrd : (vs.flatMap ordinary).Perm ((List.range (q-1)).map (·+1)) := by
    have h1 := (collect_appends vs D (putBlocks [(b,[x]),(c,[y])])).trans
      ((putBlocks_perm [(b,[x]),(c,[y])]).append_left (vs.flatMap D))
    have h2 := (collect_appends vs D (putBlocks [(b,[x,y])])).trans
      ((putBlocks_perm [(b,[x,y])]).append_left (vs.flatMap D))
    have hB : B=fun v => D v++putBlocks [(b,[x,y])] v := funext orig
    have hB' := perm; rw [hB] at hB'
    exact h1.trans (h2.symm.trans hB')
  have atA : X a=[q] := by simp [X,ordinary,D,putBlocks,ab,ac,ba]
  have atB : X b=[x] := by simp [X,ordinary,D,putBlocks,Ne.symm ab,bc]
  have atC : X c=[y] := by simp [X,ordinary,D,putBlocks,Ne.symm ac,Ne.symm bc,cc]
  have atRest (v) (va : v≠a) (vb : v≠b) (vc : v≠c) : X v=B v := by simp [X,ordinary,D,putBlocks,va,vb,vc]
  have sizes v : (children T r v).length=(X v).length := by
    by_cases va : v=a
    · simp [va,first,atA]
    by_cases vb : v=b
    · simp [vb,second,atB]
    by_cases vc : v=c
    · subst v; change raw c=_; simp [atC,(ones c).2 (.inr (.inr rfl))]
    rw [atRest v va vb vc,(sz v).1]; simp [cap,rawCut,raw,va,vb,vc]
  have pb := (member_child T r a b).1 (by simp [first])
  have pc := (member_child T r b c).1 (by simp [second])
  have bound : x<q := by
    have m : x∈(List.range (q-1)).map (·+1) := perm.mem_iff.mp (List.mem_flatMap.mpr ⟨b,List.mem_finRange b,by rw [xy]; simp⟩)
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp m; simp at hk; omega
  have zero := (sz b).2; rw [xy] at zero; simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at zero
  have dc : T.deg c=2 := (names c).2 (.inr (.inr rfl))
  apply max_swap_finish odd T r a b b c c rc br cr bc first (by simp)
    (by simp [Ne.symm ac,Ne.symm bc]; omega) X sizes (append_max (by omega) a ordinary pmOrd)
    atA q x (by omega) (by simp [pb.2,atA]) (by simp [pc.2,atB])
  · simp [atB]
  · simpa [atC] using zero
  · intro v vb vc; by_cases va : v=a
    · simp [va,atA]
    · rw [atRest v va vb vc]; exact (sz v).2

end AntimagicTrees
