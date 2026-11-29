import AntimagicTrees.FourProfilePlacement

namespace AntimagicTrees

abbrev FourSlots (q : Nat) := List (Fin q × FourCapacity)

def slotLoad {q} (slots : FourSlots q) (v : Fin q) :=
  (slots.map fun s => if s.1=v then s.2.2.2 else 0).sum

theorem slotLoad_append {q} (xs ys : FourSlots q) (v : Fin q) :
    slotLoad (xs++ys) v=slotLoad xs v+slotLoad ys v := by simp [slotLoad]

theorem slotLoad_sum {q} (slots : FourSlots q) :
    ((List.finRange q).map (slotLoad slots)).sum=(slots.map fun s => s.2.2.2).sum := by
  let blocks := slots.map fun s => (s.1,List.replicate s.2.2.2 ())
  have h := (putBlocks_perm blocks).length_eq
  have point v : (putBlocks blocks v).length=slotLoad slots v := by
    simp only [putBlocks,blocks,List.flatMap_map,List.length_flatMap,slotLoad]
    congr 1
    apply List.map_congr_left
    intro s _
    by_cases e : s.1=v
    · simp [e]
    · simp [e,Ne.symm e]
  simpa only [List.length_flatMap,Function.comp_def,point,blocks,List.map_map,List.length_replicate] using h

theorem slotLoad_absent {q} {xs : FourSlots q} {v : Fin q} (absent : v∉xs.map Prod.fst) :
    slotLoad xs v=0 := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simpa [slotLoad,Ne.symm absent.1] using ih absent.2

theorem slotLoad_unique {q} {xs : FourSlots q} (nd : (xs.map Prod.fst).Nodup)
    {s} (mem : s∈xs) : slotLoad xs s.1=s.2.2.2 := by
  induction xs with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|later
    · have h := slotLoad_absent outside
      simpa [slotLoad] using h
    · have diff : t.1≠s.1 := fun e => outside (e ▸ List.mem_map.mpr ⟨s,later,rfl⟩)
      simpa [slotLoad,diff] using ih tail later

private def copies {q} (f : Fin q → Nat) :=
  (List.finRange q).flatMap fun v => List.replicate (f v) v

private theorem copies_count {q} (f : Fin q → Nat) (v : Fin q) : (copies f).count v=f v := by
  let g (i : Fin q) := List.replicate (f i) i
  have h := (List.perm_cons_erase (List.mem_finRange v)).flatMap_right g
  have tail : v∉((List.finRange q).erase v).flatMap g := by
    intro mem
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp mem
    have eq : v=i := (List.mem_replicate.mp hv).2
    exact (List.nodup_finRange _).not_mem_erase (eq ▸ hi)
  simpa [copies,g,List.flatMap_cons,List.count_eq_zero.mpr tail] using h.count_eq v

private def auxSlots {q} (w : Nat) (xs : List (Fin q)) : FourSlots q :=
  xs.map fun v => (v,none,[],w)

private theorem aux_load {q} (w : Nat) (xs : List (Fin q)) (v : Fin q) :
    slotLoad (auxSlots w xs) v=w*xs.count v := by
  induction xs with
  | nil => simp [auxSlots,slotLoad]
  | cons i is ih => by_cases eq : i=v <;>
      simp_all [auxSlots,slotLoad,eq_comm,Nat.mul_add] <;> omega

private theorem aux_caps {q} (w : Nat) (xs : List (Fin q)) :
    (auxSlots w xs).map Prod.snd=List.replicate xs.length (none,[],w) := by
  simp [auxSlots,List.map_map,Function.comp_def,List.map_const']

theorem four_extend_slots {q} (T : FinTree q) (r : Fin q) (odd : q%2=1) (large : 57≤q)
    (base : FourSlots q) (fit : ∀ v, slotLoad base v≤(children T r v).length)
    (room : ∀ v, (children T r v).length-slotLoad base v≠1)
    (size : (base.map fun p => p.2.2.2).sum≤20) :
    ∃ spare∈[2,3], ∃ extra : FourSlots q,
      extra.map Prod.snd=List.replicate ((base.map fun p => p.2.2.2).sum%2) (none,[],3) ++
        [(none,[],spare),(none,[],spare)] ∧
      ∀ v, slotLoad (base++extra) v≤(children T r v).length ∧
        (children T r v).length-slotLoad (base++extra) v≠1 := by
  obtain ⟨pairs,triples,cap,forced,spares⟩ := four_profile_spares T r odd large (slotLoad base)
    fit room (by rwa [slotLoad_sum])
  rw [slotLoad_sum] at forced spares
  let f := (base.map fun p => p.2.2.2).sum%2
  let ps := copies pairs
  let ts := copies triples
  have pl : ps.length=((List.finRange q).map pairs).sum := by simp [ps,copies,List.length_flatMap]
  have tl : ts.length=((List.finRange q).map triples).sum := by simp [ts,copies,List.length_flatMap]
  have fl : f≤ts.length := tl ▸ forced
  let first := ts.take f
  let rest := ts.drop f
  have firstLen : first.length=f := by simp [first,Nat.min_eq_left fl]
  have tcount v : first.count v+rest.count v=triples v := by
    rw [←List.count_append,show first++rest=ts from List.take_append_drop ..,copies_count]
  rcases spares with many|many
  · have enough : 2≤ps.length := pl ▸ many
    let p := ps.take 2
    have len : p.length=2 := by simp [p,Nat.min_eq_left enough]
    refine ⟨2,by simp,auxSlots 3 first++auxSlots 2 p,?_,?_⟩
    · simp [aux_caps,firstLen,len,f,List.replicate_succ]
    · intro v
      have hp : p.count v+(ps.drop 2).count v=pairs v := by
        rw [←List.count_append,show p++ps.drop 2=ps from List.take_append_drop ..,copies_count]
      have := tcount v
      have := (cap v).1
      simp only [slotLoad_append,aux_load]
      omega
  · have enough : 2≤rest.length := by simp [rest,tl]; omega
    let p := rest.take 2
    have len : p.length=2 := by simp [p,Nat.min_eq_left enough]
    refine ⟨3,by simp,auxSlots 3 first++auxSlots 3 p,?_,?_⟩
    · simp [aux_caps,firstLen,len,f,List.replicate_succ]
    · intro v
      have hp : p.count v+(rest.drop 2).count v=rest.count v := by
        rw [←List.count_append,show p++rest.drop 2=rest from List.take_append_drop ..]
      have := tcount v
      have := (cap v).1
      simp only [slotLoad_append,aux_load]
      omega

theorem four_full_slots {q} (T : FinTree q) (r : Fin q) (odd : q%2=1) (base : FourSlots q)
    (point : ∀ v, slotLoad base v≤(children T r v).length ∧
      (children T r v).length-slotLoad base v≠1) :
    ∃ (p t : Nat) (extra : FourSlots q), t%2=0 ∧
      extra.map Prod.snd = List.replicate ((base.map fun s => s.2.2.2).sum%2) (none,[],3) ++
        List.replicate p (none,[],2) ++ List.replicate t (none,[],3) ∧
      ∀ v, slotLoad (base++extra) v=(children T r v).length := by
  let residual v := (children T r v).length-slotLoad base v
  let ps := copies (fun v => pairSlots (residual v))
  let ts := copies (fun v => residual v%2)
  let f := (base.map fun s => s.2.2.2).sum%2
  have pointwise v : (children T r v).length=slotLoad base v+2*ps.count v+3*ts.count v := by
    have := point v
    dsimp only [ps,ts]
    rw [copies_count,copies_count]
    dsimp only [pairSlots,residual]
    omega
  have size := congrArg id (slotLoad_sum (base++auxSlots 2 ps++auxSlots 3 ts))
  have full : slotLoad (base++auxSlots 2 ps++auxSlots 3 ts)=(fun v => (children T r v).length) := by
    funext v; simpa only [slotLoad_append,aux_load] using (pointwise v).symm
  simp only [id_eq,full,children_total,List.map_append,List.sum_append] at size
  have total (w : Nat) (xs : List (Fin q)) :
      ((auxSlots w xs).map fun s => s.2.2.2).sum=w*xs.length := by
    simp [auxSlots,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [total,total] at size
  let first := ts.take f
  let rest := ts.drop f
  have fl : first.length=f := by simp [first,f]; omega
  have rl : rest.length%2=0 := by simp [rest,f]; omega
  refine ⟨ps.length,rest.length,auxSlots 3 first++auxSlots 2 ps++auxSlots 3 rest,rl,?_,?_⟩
  · simp only [List.map_append,aux_caps,fl,f]
  · intro v
    have h : first.count v+rest.count v=ts.count v := by rw [←List.count_append,List.take_append_drop]
    have h' := pointwise v
    simp only [slotLoad_append,aux_load]
    omega

end AntimagicTrees
