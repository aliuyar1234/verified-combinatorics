import GracefulTrees.InternalNumbering
import GracefulTrees.LongMiddle
import GracefulTrees.TwoShortInternal

namespace GracefulTrees

/-- The two vertex numbers of an edge, for arithmetic proofs of reindexing. -/
private def ends (P : RootedPattern) (i : Fin P.size) :=
  ((P.edge i).1.val, (P.edge i).2.val)

private def adjacent (p q : Nat × Nat) :=
  (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1)

private structure Numbering (P Q : RootedPattern) where
  size : P.size=Q.size
  v : Nat → Nat
  e : Nat → Nat
  vb : ∀ i, i≤P.size → v i≤Q.size
  eb : ∀ i, i<P.size → e i<Q.size
  vi : ∀ i j, i≤P.size → j≤P.size → v i=v j → i=j
  ei : ∀ i j, i<P.size → j<P.size → e i=e j → i=j
  edges : ∀ i : Fin P.size, let p := ends P i
    adjacent (v p.1,v p.2) (ends Q ⟨e i,eb i i.isLt⟩)

private def Numbering.pull {P Q} (N : Numbering P Q) (L : RootedLabeling Q)
    (root : N.v P.root=Q.root.val) : RootedLabeling P := by
  let v (i : Fin (P.size+1)) : Fin (Q.size+1) := ⟨N.v i, Nat.lt_succ_of_le (N.vb i (Nat.le_of_lt_succ i.isLt))⟩
  let e (i : Fin P.size) : Fin Q.size := ⟨N.e i,N.eb i i.isLt⟩
  let f (i : Fin (P.size+1)) : Fin (P.size+1) := Fin.cast (by rw [N.size]) (L.label (v i))
  have wt (i : Fin P.size) : edgeWeight (fun x => (f x).val) (P.edge i) =
      edgeWeight (fun x => (L.label x).val) (Q.edge (e i)) := by
    rcases N.edges i with ⟨h,k⟩ | ⟨h,k⟩
    · have h₁ : v (P.edge i).1=(Q.edge (e i)).1 := Fin.ext h
      have h₂ : v (P.edge i).2=(Q.edge (e i)).2 := Fin.ext k
      simp only [f,edgeWeight,Fin.val_cast,h₁,h₂]
    · have h₁ : v (P.edge i).1=(Q.edge (e i)).2 := Fin.ext h
      have h₂ : v (P.edge i).2=(Q.edge (e i)).1 := Fin.ext k
      simp only [f,edgeWeight,Fin.val_cast,h₁,h₂]
      unfold absDiff; split <;> split <;> omega
  refine ⟨f,?_,?_,fun i => (wt i).symm ▸ L.positive _,?_⟩
  · intro i j eq
    have h : L.label (v i)=L.label (v j) := Fin.ext (congrArg (fun z : Fin (P.size+1) => z.val) eq)
    exact Fin.ext (N.vi _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (congrArg Fin.val (L.inj _ _ h)))
  · have h : v P.root=Q.root := Fin.ext root
    apply Fin.ext; change (L.label (v P.root)).val=0
    rw [h,L.zero]; rfl
  · intro i j h
    have eq := L.distinct _ _ ((wt i).symm.trans (h.trans (wt j)))
    exact Fin.ext (N.ei _ _ i.isLt j.isLt (congrArg Fin.val eq))

private theorem spiderEnds (a b m c : Nat) (i : Fin (internalThreeSpider a b m c).size) :
    ends (internalThreeSpider a b m c) i =
      (if i.val=a ∨ i.val=a+b then 0 else i.val,i.val+1) := by
  by_cases h : i.val=a ∨ i.val=a+b <;> simp [ends,internalThreeSpider,threeArmSpider,h]

private theorem bridgeEnds (A B : RootedPattern) (u v) (i : Fin (A.bridge B u v).size) :
    ends (A.bridge B u v) i = if h : i.val<A.size then ends A ⟨i,h⟩
      else if he : i.val=A.size then (u.val,A.size+1+v.val) else
      let p := ends B ⟨i.val-(A.size+1),by have hi := i.isLt; change i.val<A.size+1+B.size at hi; change i.val-(A.size+1)<B.size; omega⟩
      (A.size+1+p.1,A.size+1+p.2) := by
  induction i using (Fin.addCases (m:=A.size+1) (n:=B.size)) with
  | left i =>
    induction i using Fin.lastCases with
    | last => simp [ends,RootedPattern.bridge]
    | cast i => simp [ends,RootedPattern.bridge,i.isLt]
  | right i =>
    have h : ¬A.size+1+i.val<A.size := by omega
    have k : A.size+1+i.val≠A.size := by omega
    simp [ends,RootedPattern.bridge,h,k]

private theorem pathEnds (a b) (i : Fin (junctionPath a b).size) :
    ends (junctionPath a b) i=(i.val,i.val+1) := rfl

theorem internal_zero_half_exterior {a b m c : Nat} (hm : 0<m)
    (ok : a+m≠2 ∨ c≠2) (room : (a+m+c)/2<b) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  have F := half_path_exterior_spider_zero a m c (b-1) ok (by omega)
  have G := internal_zero_of_exterior_path a (b-1) m c hm true F
  simpa only [show b-1+1=b by omega] using G

theorem internal_zero_two_short (m c : Nat) (hm : 0<m) :
    Nonempty (RootedLabeling (internalThreeSpider 2 2 m c)) := by
  let P := internalThreeSpider 2 2 m c
  let Q := two_short_spider m c
  let v (i : Nat) := if i≤4 then c+m+i else c+m-(i-4)
  let e (i : Nat) := if i<4 then c+m+i else c+m-1-(i-4)
  let N : Numbering P Q := by
    refine ⟨by change 4+(m+c)=c+m+4; omega,v,e,?_,?_,?_,?_,?_⟩
    · change ∀ i, i≤4+(m+c) → v i≤c+m+4; dsimp [v]; grind
    · change ∀ i, i<4+(m+c) → e i<c+m+4; dsimp [e]; grind
    · change ∀ i j, i≤4+(m+c) → j≤4+(m+c) → v i=v j → i=j; dsimp [v]; grind
    · change ∀ i j, i<4+(m+c) → j<4+(m+c) → e i=e j → i=j; dsimp [e]; grind
    · intro i
      have hi : i.val<4+(m+c) := i.isLt
      rw [spiderEnds]; dsimp only [ends,Q,two_short_spider,adjacent,TwoShortInternal.parent,Fin.val_succ,v,e]
      grind
  obtain ⟨L⟩ := two_short_spider_internal_zero m c hm
  exact ⟨N.pull L (by change v (4+m)=c; dsimp [v]; grind)⟩


private def hubVertex (m a x : Nat) :=
  if x=a then 0 else if x=0 then m+1+a else m+1+x

private def coreEnds (m a i : Nat) : Nat × Nat :=
  if i<m+1 then (i,i+1)
  else (hubVertex m a (i-(m+1)),hubVertex m a (i-(m+1)+1))

private theorem unitEnds (m a b : Nat) (i : Fin (unit_middle_core m a b).size) :
    ends (unit_middle_core m a b) i = coreEnds m a i := by
  by_cases h : i.val<m+1
  · simp [ends,unit_middle_core,RootedPattern.joinAt,UnitMiddleSpine,leftVertex,coreEnds,h]
  · simp only [ends,unit_middle_core,RootedPattern.joinAt,UnitMiddleSpine,junctionPath,
      RootedPattern.zeroFirst,coreEnds,h,ite_false,rightVertex,leftVertex,swapRoot,
      ← Fin.val_inj,Fin.val_zero,Fin.val_succ,Fin.val_castSucc,hubVertex]
    grind

private def extendedEnds (m a b i : Nat) :=
  if i<m+1+(a+b) then coreEnds m a i
  else (if i=m+1+(a+b) then m+1 else i,i+1)

private theorem pullMiddle {a b m c : Nat} (ha : 0<a) (hb : 0<b) (hm : 0<m) (hc : 0<c)
    {Q : RootedPattern} (size : Q.size=m+c+(a+b)) (root : Q.root.val=m)
    (edge : ∀ i, ends Q i=extendedEnds m a b i) (L : RootedLabeling Q) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  let P := internalThreeSpider a b m c
  let v (i : Nat) := if i≤a then hubVertex m a (a-i) else if i≤a+b then m+1+i
    else if i≤a+b+(m+1) then i-(a+b) else i
  let e (i : Nat) := if i<a then m+1+(a-1-i) else if i<a+b then m+1+i
    else if i<a+b+(m+1) then i-(a+b) else i
  have sz : P.size=a+b+(m+c) := rfl
  let N : Numbering P Q := by
    refine ⟨by omega,v,e,?_,?_,?_,?_,?_⟩
    · rw [sz,size]; dsimp [v,hubVertex]; grind
    · rw [sz,size]; dsimp [e]; grind
    · rw [sz]; dsimp [v,hubVertex]; grind
    · rw [sz]; dsimp [e]; grind
    · intro i
      have hi : i.val<a+b+(m+c) := i.isLt
      rw [spiderEnds,edge]
      dsimp only [adjacent,v,e,extendedEnds,coreEnds,hubVertex]
      grind
  exact ⟨N.pull L (by rw [root]; change v (a+b+m)=m; dsimp [v]; grind)⟩

theorem internal_zero_unit {a b m : Nat} (ha : 0<a) (hb : 0<b) (hm : 0<m) :
    Nonempty (RootedLabeling (internalThreeSpider a b m 1)) := by
  obtain ⟨L⟩ := unit_middle_core_zero m a b
  apply pullMiddle ha hb hm (by decide) rfl rfl _ L
  intro i
  have hi : i.val<m+1+(a+b) := i.isLt
  simp [extendedEnds,hi,unitEnds m a b i]

theorem internal_zero_long_middle {a b m c : Nat} (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (ok : a≠2 ∨ b≠2) (room : (a+b+m)/2+3≤c) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  obtain ⟨L⟩ := long_middle_spider_internal_zero m a b (c-2) ok (by omega)
  apply pullMiddle ha hb hm (by omega) (by change m+1+(a+b)+1+(c-2+0)=m+c+(a+b); omega) rfl _ L
  intro i
  rw [bridgeEnds]
  simp only [extendedEnds,unit_middle_core,UnitMiddleSpine,RootedPattern.joinAt,
    RootedPattern.zeroFirst,junctionPath] at *
  split
  · rename_i h
    exact unitEnds m a b ⟨i.val,h⟩
  · rename_i h
    split <;> rename_i k
    · simp [k,unit_middle_tip,leftVertex]
    · simp [ends]; omega


private theorem Numbering.prescribe {P Q : RootedPattern} (N : Numbering P Q) {x : Fin (P.size+1)} {y : Fin (Q.size+1)} {r : Nat}
    (h : N.v x=y.val) (H : PrescribedVertex Q y r) : PrescribedVertex P x r := by
  obtain ⟨z,L,hz⟩ := H
  let idx (i : Fin (P.size+1)) : Fin (Q.size+1) :=
    ⟨N.v i,Nat.lt_succ_of_le (N.vb _ (Nat.le_of_lt_succ i.isLt))⟩
  have inj (i j) (e : idx i=idx j) := Fin.ext (N.vi i j (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) (congrArg Fin.val e))
  let vs := (List.finRange (P.size+1)).map idx
  have mem : z∈vs := by
    apply Classical.byContradiction; intro miss
    have nd : vs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne e => ne (inj _ _ e))
    have count := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (l₂:=List.finRange _) (fun _ _ => List.mem_finRange _)
    simp [vs,N.size] at count; omega
  obtain ⟨w,_,hw⟩ := List.mem_map.mp mem
  let M : Numbering {P with root := w} {Q with root := z} :=
    ⟨N.size,N.v,N.e,N.vb,N.eb,N.vi,N.ei,N.edges⟩
  let F := M.pull L (congrArg Fin.val hw)
  refine ⟨w,F,?_⟩
  change (L.label (idx x)).val=r
  rw [show idx x=y from Fin.ext h,hz]

/-- Number outward from the tip of the j-arm through the hub, then along
the a-arm. The last b vertices form the other arm at that same hub. -/
private abbrev tipSpider (a b j : Nat) : RootedPattern where
  size := j+a+b
  root := 0
  edge := fun i => (if i.val=j+a then ⟨j,by omega⟩ else i.castSucc,i.succ)

private theorem tipEnds (a b j : Nat) (i : Fin (tipSpider a b j).size) :
    ends (tipSpider a b j) i=(if i.val=j+a then j else i.val,i.val+1) := by
  by_cases h : i.val=j+a <;> simp [ends,tipSpider,h]

private theorem pullGraftTip {a b j r : Nat} (hb : 0<b)
    (V : PrescribedVertex ((junctionPath (a+j) 0).bridge (junctionPath (b-1) 0)
        ⟨j,by change j<a+j+0+1; omega⟩ 0)
      (Fin.castAdd (b-1+1) (0 : Fin (a+j+1))) r) :
    PrescribedVertex (tipSpider a b j) 0 r := by
  let P := tipSpider a b j
  let Q := (junctionPath (a+j) 0).bridge (junctionPath (b-1) 0) ⟨j,by change j<a+j+0+1; omega⟩ 0
  have sz : P.size=Q.size := by change j+a+b=a+j+0+1+(b-1+0); omega
  let N : Numbering P Q := by
    refine ⟨sz,id,id,by simp [sz],by simp [sz],by simp,by simp,?_⟩
    intro i
    rw [tipEnds,bridgeEnds]
    dsimp only [junctionPath,adjacent,id,Fin.val_zero]
    split <;> simp only [pathEnds] <;> grind
  exact N.prescribe rfl V

private theorem junctionTip {a b j r : Nat}
    (V : PrescribedVertex (junctionPath a b) (junctionPath a b).root r)
    (room : j=0 ∨ startFits j r) : PrescribedVertex (tipSpider a b j) 0 r := by
  let v (i : Nat) := if i<j then i else if i≤j+a then j+(j+a-i) else i
  let e (i : Nat) := if i<j then i else if i<j+a then j+(j+a-1-i) else i
  let P := tipSpider a b j
  have use {Q : RootedPattern} (sz : Q.size=j+a+b)
      (get : ∀ i : Fin Q.size, ends Q i =
        (i.val,if i.val+1=j then j+a else i.val+1))
      {y : Fin (Q.size+1)} (atTip : y.val=v 0) (H : PrescribedVertex Q y r) :
      PrescribedVertex P 0 r := by
    let N : Numbering P Q := by
      refine ⟨sz.symm,v,e,?_,?_,?_,?_,?_⟩
      · rw [sz]; change ∀ i, i≤j+a+b → v i≤j+a+b; dsimp [v]; grind
      · rw [sz]; change ∀ i, i<j+a+b → e i<j+a+b; dsimp [e]; grind
      · dsimp [v]; grind
      · dsimp [e]; grind
      · intro i
        rw [tipEnds,get]; dsimp only [v,e,adjacent]; grind
    exact N.prescribe atTip.symm H
  cases j with
  | zero =>
    apply use (Q:=junctionPath a b) (by simp) _ _ V
    · intro i; rw [pathEnds]; simp
    · simp [v]
  | succ k =>
    have fits : startFits (k+1) r := room.resolve_left (by omega)
    have H := prescribed_tip_prefix V k (by obtain ⟨h,_⟩ := fits; omega) fits.2
    apply use (Q:=tipPrefixPattern (junctionPath a b) (junctionPath a b).root k)
      (by change k+0+1+(a+b)=k+1+a+b; omega) _ _ H
    · intro i
      rw [bridgeEnds]
      dsimp only [junctionPath,Fin.val_last]
      split <;> simp only [pathEnds] <;> grind
    · simp [v]

private theorem joinTip {a b m c j r : Nat} (ha : 0<a) (hb : 0<b) (hj : j<m)
    (B : EndpointBlock c (m-1-j) r) (V : PrescribedVertex (tipSpider a b j) 0 r) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  let d := m-1-j
  let P := internalThreeSpider a b m c
  let Q := (junctionPath c d).bridge (tipSpider a b j) (Fin.last (c+d)) 0
  let v (i : Nat) := if i≤a+b then c+m+i else c+m-(i-(a+b))
  let e (i : Nat) := if i<a+b then c+m+i else c+m-1-(i-(a+b))
  have sz : P.size=a+b+(m+c) := rfl
  have sq : Q.size=c+d+1+(j+a+b) := rfl
  let N : Numbering P Q := by
    refine ⟨by dsimp [d] at sq; omega,v,e,?_,?_,?_,?_,?_⟩
    · rw [sz,sq]; dsimp [v,d]; grind
    · rw [sz,sq]; dsimp [e,d]; grind
    · rw [sz]; dsimp [v]; grind
    · rw [sz]; dsimp [e]; grind
    · intro i
      have hi : i.val<a+b+(m+c) := i.isLt
      rw [spiderEnds,bridgeEnds]
      dsimp only [junctionPath,Fin.val_last,Fin.val_zero]
      split <;> simp only [pathEnds,tipEnds] <;> dsimp only [adjacent,v,e,d] at * <;> grind
  obtain ⟨L⟩ := endpoint_block_join _ B V
  exact ⟨N.pull L (by change v (a+b+m)=c; dsimp [v]; grind)⟩


private theorem pathOfTip {a b r : Nat} (H : PrescribedVertex (tipSpider a b 0) 0 r) :
    PrescribedVertex (junctionPath a b) (junctionPath a b).root r := by
  let v (i : Nat) := if i≤a then a-i else i
  let e (i : Nat) := if i<a then a-1-i else i
  let N : Numbering (junctionPath a b) (tipSpider a b 0) := by
    refine ⟨by simp,v,e,?_,?_,?_,?_,?_⟩
    · change ∀ i, i≤a+b → v i≤0+a+b; dsimp [v]; grind
    · change ∀ i, i<a+b → e i<0+a+b; dsimp [e]; grind
    · dsimp [v]; grind
    · dsimp [e]; grind
    · intro i; rw [pathEnds,tipEnds]; dsimp only [adjacent,v,e]; grind
  exact N.prescribe (by change v a=0; simp [v]) H

/-- Arithmetic alternatives prescribing a label on the exterior component. -/
def tipFits (a b j v : Nat) : Prop :=
  v=0 ∨
  (v=(a+j)/2 ∧ j/2<b) ∨
  (v≤(a+j)/2 ∧ (a+j)/2<b ∧ (v=0 ∨ a+j+1≠4*v+1)) ∨
  ((j=0 ∨ startFits j v) ∧
    ((a/2+3*v<b) ∨
     (v≤a/2 ∧ a/2<b ∧ (v=0 ∨ a+1≠4*v+1)) ∨
     (let s := a/2+b/2-v
      2≤b ∧ v≤a/2+b/2 ∧ s≤a/2 ∧ (s=0 ∨ a+1≠4*s+1) ∧
      a/2-s≤(b-1)/2 ∧ (a/2-s=0 ∨ b≠4*(a/2-s)+1)) ∨
     (a=5 ∧ b=5 ∧ v=7) ∨ (a=9 ∧ b=9 ∧ v=12)))

private theorem tipOfFits {a b j v : Nat} (hb : 0<b) (h : tipFits a b j v) :
    PrescribedVertex (tipSpider a b j) 0 v := by
  rcases h with rfl | ⟨rfl,room⟩ | ⟨low,room,ok⟩ | ⟨room,base⟩
  · apply junctionTip _ (by unfold startFits; omega)
    by_cases ok : a≠2 ∨ b≠2
    · obtain ⟨F,_,_,_⟩ := alpha_path_prescribed_zero a b ok
      exact ⟨_,F,congrArg Fin.val F.zero⟩
    · apply prescribed_junction_small; omega
  · exact pullGraftTip hb (cut_start_spider_tip a j (b-1) (by omega))
  · exact pullGraftTip hb (exterior_graft_prescribed_tip a j (b-1) v low ok (by omega))
  · apply junctionTip _ room
    rcases base with small | ⟨low,ext,ok⟩ | ref | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact prescribed_junction_small _ _ _ small
    · apply pathOfTip
      apply pullGraftTip hb
      apply exterior_graft_prescribed_tip <;> omega
    · obtain ⟨minB,bound,low,okA,fit,okB⟩ := ref
      have H := prescribed_junction_reflected a b (a/2+b/2-v) minB low okA fit okB
      simpa only [show a/2+1+(b-2-(b-1)/2)-(a/2+b/2-v)=v by omega] using H
    · exact prescribed_junction_5_5
    · exact prescribed_junction_9_9

theorem internal_zero_split {a b m c j r v : Nat} (ha : 0<a) (hb : 0<b) (hc : 2≤c)
    (hj : j<m) (endFits : endpointFits c (m-1-j) r)
    (orient : v=r ∨ v+r=a+b+j) (fits : tipFits a b j v) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  apply joinTip ha hb hj (endpointBlock_of_fits hc endFits)
  have V := tipOfFits hb fits
  rcases orient with rfl | eq
  · exact V
  · simpa only [show (tipSpider a b j).size-v=r by change j+a+b-v=r; omega] using V.complement

end GracefulTrees
