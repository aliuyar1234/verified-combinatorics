import GracefulTrees.TripleSpine

namespace GracefulTrees

private structure Node (m : Nat) where
  spine : Fin (m+1)
  arm : Fin 5
  depth : Nat
deriving DecidableEq

private def Node.rank {m} (p : Node m) := p.spine.val+p.depth
private def origin (m : Nat) : Node m := ⟨0,0,0⟩
private def Shape (m : Nat) := Fin (m+1) → Fin 5 → Nat
private def Allowed {m} (len : Shape m) (p : Node m) :=
  p.depth≤len p.spine p.arm ∧ (p.depth=0 → p.arm=0)

private def raw {m} (len : Shape m) := (List.finRange (m+1)).flatMap fun i =>
  (⟨i,0,0⟩ : Node m) :: (List.finRange 5).flatMap fun j =>
    (List.range (len i j)).map fun t => (⟨i,j,t+1⟩ : Node m)

private theorem inRaw {m len} (p : Node m) : p∈raw len ↔ Allowed len p := by
  constructor
  · intro h; obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hit with rfl | h
    · exact ⟨Nat.zero_le _,fun _ => rfl⟩
    · obtain ⟨j,_,row⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp row
      have b := List.mem_range.mp ht; exact ⟨b,by simp⟩
  · rintro ⟨b,normal⟩; apply List.mem_flatMap.mpr
    refine ⟨p.spine,List.mem_finRange _,?_⟩
    by_cases z : p.depth=0
    · exact List.mem_cons.mpr (Or.inl (by cases p; simp_all))
    · apply List.mem_cons.mpr; right; apply List.mem_flatMap.mpr
      refine ⟨p.arm,List.mem_finRange _,List.mem_map.mpr ⟨p.depth-1,List.mem_range.mpr (by omega),?_⟩⟩
      cases p; simp_all; omega

private def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x∈xs then unique xs else x::unique xs

private theorem uniqueSpec {α : Type} [DecidableEq α] (xs : List α) :
    (unique xs).Nodup ∧ ∀ x, x∈unique xs ↔ x∈xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    by_cases h : a∈xs
    · simp only [unique,h,ite_true,ih.1,true_and]
      intro x; rw [ih.2 x]; simp only [List.mem_cons]; constructor
      · exact Or.inr
      · exact fun e => e.elim (fun eq => eq ▸ h) id
    · simp [unique,h,ih.1,ih.2]

private def tail {m} (len : Shape m) :=
  (unique ((raw len).filter fun x => decide (x≠origin m))).mergeSort (fun x y => decide (x.rank≤y.rank))
private def nodes {m} (len : Shape m) := origin m :: tail len

private theorem nodeFacts {m} (len : Shape m) : (nodes len).Nodup ∧
    (∀ p, p∈nodes len ↔ Allowed len p) ∧ (nodes len).Pairwise (fun x y => x.rank≤y.rank) := by
  let xs := (raw len).filter fun x => decide (x≠origin m)
  have perm : (tail len).Perm (unique xs) := List.mergeSort_perm _ _
  have mem (p) : p∈tail len ↔ Allowed len p ∧ p≠origin m := by
    rw [perm.mem_iff,(uniqueSpec xs).2]; simp [xs,inRaw]
  refine ⟨List.nodup_cons.mpr ⟨by simp [mem],perm.nodup_iff.mpr (uniqueSpec xs).1⟩,?_,?_⟩
  · intro p; simp only [nodes,List.mem_cons,mem]; by_cases z : p=origin m
    · subst p; simp [Allowed,origin]
    · simp [z]
  · apply List.pairwise_cons.mpr
    refine ⟨fun _ _ => Nat.zero_le _,?_⟩
    have h := List.pairwise_mergeSort
      (le:=fun x y : Node m => decide (x.rank≤y.rank)) (fun _ _ _ a b => by simp at a b ⊢; omega)
      (fun _ _ => by simp; omega) (unique xs)
    exact h.imp (fun e => of_decide_eq_true e)

private def back {m} (p : Node m) : Node m :=
  if p.depth=0 then ⟨⟨p.spine.val-1,by have h := p.spine.isLt; omega⟩,0,0⟩
  else if p.depth=1 then ⟨p.spine,0,0⟩ else ⟨p.spine,p.arm,p.depth-1⟩

private theorem backAllowed {m len} {p : Node m} (h : Allowed len p) : Allowed len (back p) := by
  unfold back Allowed; (repeat' split) <;> dsimp only [] <;> have := h.1 <;> omega

private theorem backLt {m len} {p : Node m} (h : Allowed len p) (ne : p≠origin m) :
    (back p).rank<p.rank := by
  have nonz : 0<p.spine.val ∨ 0<p.depth := by
    by_cases d : p.depth=0
    · left; by_cases s : p.spine.val=0
      · have eq : p.spine=0 := Fin.ext s
        have a := h.2 d; cases p; simp_all [origin]
      · omega
    · omega
  unfold back Node.rank; (repeat' split) <;> dsimp only [] <;> omega

private theorem indexInj {m} {len : Shape m} {i j : Nat} (a : i<(nodes len).length) (b : j<(nodes len).length)
    (eq : (nodes len)[i]=(nodes len)[j]) : i=j := by
  have pair := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (nodeFacts len).1)
  by_cases lt : i<j
  · exact False.elim (pair i j a b lt eq)
  by_cases gt : j<i
  · exact False.elim (pair j i b a gt eq.symm)
  omega

private def sz {m} (len : Shape m) := (tail len).length
private theorem lengthNodes {m} (len : Shape m) : (nodes len).length=sz len+1 := rfl
private def node {m} (len : Shape m) (v : Fin (sz len+1)) :=
  (nodes len)[v.val]'(by rw [lengthNodes]; exact v.isLt)
private theorem nodeAllowed {m} (len : Shape m) (v : Fin (sz len+1)) : Allowed len (node len v) :=
  ((nodeFacts len).2.1 _).mp (List.getElem_mem _)
private def num {m} (len : Shape m) (p : Node m) (h : Allowed len p) : Fin (sz len+1) :=
  ⟨(nodes len).idxOf p,by rw [← lengthNodes]; exact List.idxOf_lt_length_of_mem (((nodeFacts len).2.1 _).mpr h)⟩
private theorem nodeNum {m len} {p : Node m} (h : Allowed len p) : node len (num len p h)=p :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (((nodeFacts len).2.1 _).mpr h))

/-- A numbered pattern determined entirely by the length of the spine and the
length of every outward arm. Every non-root vertex has its unique shallower parent. -/
def spinePattern (m : Nat) (len : Fin (m+1) → Fin 5 → Nat) : RootedPattern where
  size := sz len
  root := 0
  edge := fun i => (num len (back (node len i.succ)) (backAllowed (nodeAllowed len _)),i.succ)

private theorem finiteBound {a b} (f : Fin a → Fin b) (inj : ∀ i j, f i=f j → i=j) : a≤b := by
  have nd : ((List.finRange a).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (inj _ _ eq))
  simpa using nd.length_le_of_subset (l₂:=List.finRange b) (fun _ _ => List.mem_finRange _)

theorem FinTree.SpineArms.realizes {n m T P} (D : @FinTree.SpineArms n m T P)
    (full : ∀ x, ∃ i, (D.arms i).Covers x) :
    RealizesPattern T (spinePattern m (fun i => (D.arms i).length)) := by
  let len : Shape m := fun i => (D.arms i).length
  let f (p : Node m) := (D.arms p.spine).vertex p.arm p.depth
  let v (i : Fin (sz len+1)) := f (node len i)
  have injNode {p q : Node m} (a : Allowed len p) (b : Allowed len q) (eq : f p=f q) : p=q := by
    have same := D.disjoint p.spine q.spine _ ⟨p.arm,p.depth,a.1,eq⟩ ⟨q.arm,q.depth,b.1,rfl⟩
    cases p with | mk i j d =>
      cases q with | mk k l s =>
        change i=k at same; subst k
        obtain ⟨depth,arm⟩ := (D.arms i).inj _ _ _ _ a.1 b.1 eq
        change d=s at depth; change d=0 ∨ j=l at arm; subst s; rcases arm with z | e
        · have x : j=0 := a.2 z; have y : l=0 := b.2 z; subst j; subst l; rfl
        · subst l; rfl
  have inj (i j) (eq : v i=v j) : i=j := Fin.ext (indexInj (len:=len)
    (by rw [lengthNodes]; exact i.isLt) (by rw [lengthNodes]; exact j.isLt)
    (injNode (nodeAllowed _ i) (nodeAllowed _ j) eq))
  have surj (x : Fin n) : ∃ i, v i=x := by
    obtain ⟨i,j,t,ht,e⟩ := full x
    let p : Node m := ⟨i,if t=0 then 0 else j,t⟩
    have h : Allowed len p := by
      by_cases z : t=0 <;> simp_all [p,Allowed,len]
    refine ⟨num len p h,?_⟩; change f (node len (num len p h))=x
    rw [nodeNum]; by_cases z : t=0 <;> simpa [f,p,z,FinTree.StarEmbedding.atHub] using e
  let inv (x) := Classical.choose (surj x)
  have right (x) : v (inv x)=x := Classical.choose_spec (surj x)
  have size : n=sz len+1 := Nat.le_antisymm
    (finiteBound inv (fun i j h => (right i).symm.trans ((congrArg v h).trans (right j))))
    (finiteBound v inj)
  have nonroot (i : Fin (sz len)) : node len i.succ≠origin m := by
    intro e
    have z : node len (0 : Fin (sz len+1))=origin m := rfl
    have idx := indexInj (len:=len) (i:=i.val+1) (j:=0)
      (by rw [lengthNodes]; have := i.isLt; omega) (by rw [lengthNodes]; omega) (e.trans z.symm)
    omega
  apply T.realizes_of_parent_numbering _ size v inj (fun _ => rfl)
  · intro i
    let p := node len i.succ; let j := num len (back p) (backAllowed (nodeAllowed len i.succ))
    change j.val≤i.val
    have diff := backLt (nodeAllowed len i.succ) (nonroot i)
    have low : node len j=back p := nodeNum _
    by_cases gt : i.val+1<j.val
    · have cmp := List.pairwise_iff_getElem.mp (nodeFacts len).2.2 (i.val+1) j.val
        (by rw [lengthNodes]; have h := i.isLt; omega) (by rw [lengthNodes]; exact j.isLt) gt
      change p.rank≤(node len j).rank at cmp; rw [low] at cmp; exact False.elim (Nat.not_le_of_gt diff cmp)
    · by_cases eq : j=i.succ
      · rw [eq] at low; change p=back p at low; have z := congrArg Node.rank low; change (back p).rank<p.rank at diff; omega
      · have z : j.val≠i.val+1 := fun e => eq (Fin.ext e); omega
  · intro i; let p := node len i.succ
    change T.adj (f (node len (num len (back p) (backAllowed (nodeAllowed len i.succ))))) (f p)=true
    rw [nodeNum]
    have h := nodeAllowed len i.succ
    have diff := backLt h (nonroot i)
    change (back p).rank<p.rank at diff
    by_cases z : p.depth=0
    · have positive : 0<p.spine.val := by simp [back,Node.rank,z] at diff; omega
      let j : Fin m := ⟨p.spine.val-1,by have := p.spine.isLt; omega⟩
      have eq : j.succ=p.spine := Fin.ext (by dsimp [j]; omega)
      have link := P.step j; rw [eq] at link
      simpa [f,back,z,FinTree.StarEmbedding.atHub,j] using link
    · have link := (D.arms p.spine).step p.arm (p.depth-1) (by have b := h.1; change p.depth≤(D.arms p.spine).length p.arm at b; omega)
      rw [show p.depth-1+1=p.depth by omega] at link
      by_cases one : p.depth=1 <;> simpa [f,back,z,one,FinTree.StarEmbedding.atHub] using link

theorem FinTree.realizes_five_leaf_skeleton {n} (T : FinTree n) (hn : 1≤n) (leaf : T.leafCount≤5) :
    ∃ m, ∃ P : T.Chain m, ∃ D : FinTree.SpineArms P,
      (∀ x, 3≤T.deg x → ∃ i, P.vertex i=x) ∧ (∀ x, ∃ i, (D.arms i).Covers x) ∧
      RealizesPattern T (spinePattern m (fun i => (D.arms i).length)) := by
  obtain ⟨m,P,D,branches,full,_⟩ := T.extract_five_leaf_spine hn leaf
  exact ⟨m,P,D,branches,full,D.realizes full⟩

end GracefulTrees
