import AntimagicTrees.FourNineRows
import AntimagicTrees.FourChainCase
import AntimagicTrees.BonusTargets

namespace AntimagicTrees

theorem extract_names {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : ys.Nodup) (incl : ∀ y∈ys, y∈xs) : ∃ zs, xs.Perm (ys++zs) := by
  induction ys generalizing xs with
  | nil => exact ⟨xs,by simp⟩
  | cons y ys ih =>
    have mem := incl y (by simp)
    obtain ⟨zs,h⟩ := ih (List.nodup_cons.mp nd).2 (xs:=xs.erase y) (fun z hz =>
      (List.mem_erase_of_ne (show z≠y from fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hz))).2 (incl z (by simp [hz])))
    exact ⟨zs,(List.perm_cons_erase mem).trans (h.cons y)⟩

theorem indexed_block {n m} (addr : Fin m → Fin n) (rows : Fin m → List Nat)
    (inj : ∀ i j, addr i=addr j → i=j) (i : Fin m) :
    putBlocks ((List.finRange m).map (fun j => (addr j,rows j))) (addr i)=rows i := by
  let f j := if addr i=addr j then rows j else []
  change ((List.finRange m).map _).flatMap _=_
  rw [List.flatMap_map]
  change (List.finRange m).flatMap f=rows i
  -- A single nonempty block retains its order under the traversal.
  have single {xs : List (Fin m)} (nd : xs.Nodup) (mem : i∈xs) : xs.flatMap f=rows i := by
    induction xs with
    | nil => simp at mem
    | cons j js ih =>
      by_cases eq : i=j
      · subst j
        have zero : js.flatMap f=[] := List.flatMap_eq_nil_iff.mpr (by
          intro t ht
          have ne : addr i≠addr t := fun h => (List.nodup_cons.mp nd).1 ((inj _ _ h) ▸ ht)
          simp [f,ne])
        simp [f,zero]
      · have ne : addr i≠addr j := fun h => eq (inj _ _ h)
        have tail := ih (List.nodup_cons.mp nd).2 ((List.mem_cons.mp mem).resolve_left eq)
        simp [f,ne,tail]
  exact single (List.nodup_finRange m) (List.mem_finRange i)

def FourParentPattern (p : Fin 5 → Fin 5) : Prop :=
  (∀ i j : Fin 4, p i.succ=p j.succ → p i.succ≠0 → i=j) ∧
    ∀ i : Fin 4, p i.succ≠i.succ ∧ p (p i.succ)≠i.succ ∧
      p (p (p i.succ))≠i.succ ∧ p (p (p (p i.succ)))≠i.succ

theorem four_parent_profile {q} (T : FinTree q) (r : Fin q) (addr : Fin 5 → Fin q)
    (inj : ∀ i j, addr i=addr j → i=j) (zero : addr 0=r)
    (wone : ∀ i : Fin 4, (children T r (addr i.succ)).length=1)
    (up : ∀ i : Fin 4, ∃ j, parent T r (addr i.succ)=addr j) :
    ∃ a b c d, let p := nineParent a b c d
      (∀ i : Fin 4, parent T r (addr i.succ)=addr (p i.succ)) ∧ FourParentPattern p := by
  classical
  let site (i : Fin 4) := addr i.succ
  have apart i : site i≠r := fun e => Fin.succ_ne_zero i (inj _ _ (e.trans zero.symm))
  let P i := Classical.choose (up i)
  have raw i : parent T r (site i)=addr (P i) := Classical.choose_spec (up i)
  let p := nineParent (P 0) (P 1) (P 2) (P 3)
  have next (i : Fin 4) : p i.succ=P i := by
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  let D i := depth T r (addr i)
  have rawSite (i : Fin 4) : parent T r (addr i.succ)=addr (p i.succ) := (raw i).trans (congrArg addr (next i).symm)
  have falls i : D (p (Fin.succ i))<D i.succ := by
    have h := (parent_spec T r (site i) (apart i)).2
    rw [raw] at h; simpa [D,next,site] using h
  have down (i : Fin 5) : D (p i)≤D i := Fin.cases (Nat.le_refl _) (fun j => Nat.le_of_lt (falls j)) i
  have copy i j (eq : p (Fin.succ i)=p j.succ) (nonzero : p i.succ≠0) : i=j := by
    have non : ∀ j : Fin 5, j≠0 → ∃ h : Fin 4, h.succ=j := Fin.cases (by simp) (fun j _ => ⟨j,rfl⟩)
    obtain ⟨h,eh⟩ := non _ nonzero
    have child (k : Fin 4) (ek : p k.succ=h.succ) : site k∈children T r (site h) :=
      (member_child ..).2 ⟨apart _,by rw [raw,←next,ek]⟩
    obtain ⟨v,hv⟩ := singleton_of_length _ (wone h)
    have hi := child i eh.symm; have hj := child j (eq.symm.trans eh.symm)
    rw [hv,List.mem_singleton] at hi hj
    exact Fin.succ_inj.mp (inj _ _ (hi.trans hj.symm))
  refine ⟨P 0,P 1,P 2,P 3,rawSite,copy,?_⟩
  intro i
  have h := falls i
  have h1 := down (p i.succ); have h2 := down (p (p i.succ)); have h3 := down (p (p (p i.succ)))
  change p i.succ≠i.succ ∧ p (p i.succ)≠i.succ ∧ p (p (p i.succ))≠i.succ ∧ p (p (p (p i.succ)))≠i.succ
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩ <;> have he := congrArg D e <;> omega

/-- An arbitrary odd tree whose four unary chains start at a single root.
Even child counts elsewhere let the remaining labels be placed in opposite pairs. -/
theorem four_chains_at_even_root {q} (T : FinTree q) (r a b c d : Fin q)
    (odd : q%2=1) (large : 9≤q)
    (nd : [r,a,b,c,d].Nodup)
    (rootRoom : 4≤(children T r r).length)
    (unary : ∀ v∈[a,b,c,d], (children T r v).length=1)
    (even : ∀ v, v∉[a,b,c,d] → (children T r v).length%2=0)
    (parents : ∀ v∈[a,b,c,d], parent T r v∈[r,a,b,c,d]) :
    GracefulAt T r := by
  classical
  let addr (i : Fin 5) := [r,a,b,c,d].get i
  let site (i : Fin 4) := addr i.succ
  have inj (i j) (eq : addr i=addr j) : i=j := by
    have h := List.pairwise_iff_getElem.mp nd
    by_cases lt : i.val<j.val
    · exact False.elim (h _ _ i.isLt j.isLt lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (h _ _ j.isLt i.isLt gt eq.symm)
    exact Fin.ext (by omega)
  have zero : addr 0=r := rfl
  have apart i : site i≠r := fun e => Fin.succ_ne_zero i (inj _ _ (e.trans zero.symm))
  have smem i : site i∈[a,b,c,d] := (List.mem_cons.mp ([r,a,b,c,d].get_mem i.succ)).resolve_left (apart i)
  have wone i : (children T r (site i)).length=1 := unary _ (smem i)
  have up i : ∃ j, parent T r (site i)=addr j := by
    obtain ⟨j,hj⟩ := List.get_of_mem (parents _ (smem i))
    exact ⟨j,hj.symm⟩
  obtain ⟨i0,i1,i2,i3,raw,pattern⟩ := four_parent_profile T r addr inj zero wone up
  let p := nineParent i0 i1 i2 i3
  let row := nineRow i0 i1 i2 i3
  have ⟨vi,pi,all,rootWidth,rootSum,atSites⟩ := nine_rows_cover i0 i1 i2 i3 pattern.1 pattern.2
  let enc := signedResidue q
  let block i := (row.blocks i).map enc
  let es := (List.finRange 5).map (fun j => (addr j,block j))
  let B := putBlocks es
  have atAddr i : B (addr i)=block i := indexed_block addr block inj i
  have away v (hv : v∉[r,a,b,c,d]) : B v=[] := List.flatMap_eq_nil_iff.mpr (by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have ne : v≠addr i := fun e => hv (e ▸ [r,a,b,c,d].get_mem i)
    simp [ne])
  have atRoot : B r=block 0 := atAddr 0
  have part := (putBlocks_perm es).trans (show (es.flatMap Prod.snd).Perm _ by
    simpa [es,block,List.flatMap_map,List.map_flatMap] using all.map enc)
  have valueMem i : row.incoming i∈signedPairs 4 := all.mem_iff.mp
    (List.mem_flatMap.mpr ⟨p i.succ,List.mem_finRange _,(atSites i).2.1⟩)
  have has i : (B (site i)).length=1 := by
    simpa [site,atAddr,block] using (atSites i).1
  have rootLen : (B r).length=4 := by simpa [atRoot,block] using rootWidth
  have exclude : r∉[a,b,c,d] := (List.nodup_cons.mp nd).1
  have fit v : (B v).length≤(children T r v).length ∧
      ((children T r v).length-(B v).length)%2=0 := by
    by_cases vr : v=r
    · subst v; have := even r exclude; rw [rootLen]; omega
    by_cases mem : v∈[a,b,c,d]
    · obtain ⟨i,eq⟩ := List.get_of_mem mem
      change site i=v at eq
      subst v; rw [has,wone]; decide
    · rw [away v (fun h => mem ((List.mem_cons.mp h).resolve_left vr))]
      simp [even _ mem]
  obtain ⟨encInj,ndUsed,sym,le⟩ := signed_pair_residues (q:=q) (e:=4) (by omega)
  refine gracefulAt_of_marked_prefixes T r odd site (fun i => enc (row.incoming i)) row.partner apart
    (fun i j eq => Fin.succ_inj.mp (inj _ _ eq))
    (fun i j eq => vi _ _ (encInj _ (valueMem i) _ (valueMem j) eq)) pi B _ [] ndUsed sym le
    (by simp) (by simp) part (fun v => (fit v).1) (fun v => by have := (fit v).2; omega) ?_ ?_ ?_ ?_
  · simp [fun v => (fit v).2,List.map_const',List.sum_replicate_nat]
  · intro i; change enc (row.incoming i)∈B (parent T r (addr i.succ)); rw [raw,atAddr]
    exact List.mem_map.mpr ⟨_,(atSites i).2.1,rfl⟩
  · intro i; rw [show B (site i)=_ from atAddr i.succ]
    exact (signedResidue_sum (q:=q) (by omega) _ _).trans (congrArg enc (atSites i).2.2)
  · intro v hv
    by_cases vr : v=r
    · subst v; rw [atRoot]
      have h := signedResidue_sum (q:=q) (by omega) 0 (row.blocks 0)
      change (row.blocks 0).sum=0 at rootSum
      simpa [enc,block,rootSum,signedResidue] using h
    · have ne : v∉[r,a,b,c,d] := by
        intro mem; obtain ⟨j,eq⟩ := List.get_of_mem mem
        induction j using Fin.cases with
        | zero => exact vr eq.symm
        | succ i => exact hv i eq
      simp [away _ ne]

theorem odd_four_through_nine {n} (T : FinTree n) (odd : n%2=1) (small : n≤9)
    (count : T.deg2Count≤4) : IsEdgeGraceful T := by
  by_cases few : T.deg2Count≤3
  · exact odd_at_most_three n (by omega) odd T few
  have four : T.deg2Count=4 := by omega
  obtain ⟨r,dr,_⟩ := even_branch_of_four T odd four
  obtain ⟨a,b,c,d,nd,names⟩ := four_names T four
  have out : r∉[a,b,c,d] := by intro h; have := (names r).2 (by simpa using h); omega
  have listed := List.nodup_cons.mpr ⟨out,nd⟩
  let w v := (children T r v).length
  have root : T.deg r=w r := by simpa [w] using degree_children T r r
  have one v (hv : v∈[a,b,c,d]) : w v=1 := by
    have de := degree_children T r v
    have neq : v≠r := fun e => out (e ▸ hv)
    have two := (names v).2 (by simpa using hv)
    simp [neq,two] at de; dsimp [w]; omega
  obtain ⟨rest,perm⟩ := extract_names listed (fun v _ => List.mem_finRange v)
  have total := (perm.map w).sum_nat
  change ((List.finRange n).map (fun v => (children T r v).length)).sum =
    w r+(w a+(w b+(w c+(w d+(rest.map w).sum)))) at total
  rw [children_total,one a (by simp),one b (by simp),one c (by simp),one d (by simp)] at total
  have nine : n=9 := by omega
  subst n
  have width (v) : w v=if v=r then 4 else if v∈[a,b,c,d] then 1 else 0 := by
    by_cases vr : v=r
    · subst v; simp; change w r=4; omega
    by_cases mem : v∈[a,b,c,d]
    · simpa only [vr,mem,ite_false,ite_true] using one v mem
    have hr := perm.mem_iff.mp (List.mem_finRange v)
    have incl : v∈rest := (List.mem_append.mp hr).resolve_left (by simp only [List.mem_cons] at *; grind)
    have bound := ((List.perm_cons_erase incl).map w).sum_nat
    simp only [List.map_cons,List.sum_cons] at bound
    simp only [vr,mem,ite_false]; change w v=0; omega
  apply (four_chains_at_even_root T r a b c d odd (by decide) listed
    (by change 4≤w r; rw [width]; simp) one ?_ ?_).edgeGraceful
  · intro v hv; change w v%2=0; rw [width]; by_cases e : v=r <;> simp [e,hv]
  · intro v hv
    have vr : v≠r := fun e => out (e ▸ hv)
    have pos := List.length_pos_of_mem ((member_child T r (parent T r v) v).2 ⟨vr,rfl⟩)
    change 0<w _ at pos
    rw [width] at pos
    split at pos <;> grind

end AntimagicTrees
