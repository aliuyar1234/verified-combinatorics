import GracefulTrees.BridgeJoin
import GracefulTrees.Bridge
import GracefulTrees.SkeletonExtract

namespace GracefulTrees

/-- An injective placement of a numbered pattern in the given tree. -/
structure PatternMap {n} (T : FinTree n) (P : RootedPattern) where
  vertex : Fin (P.size+1) → Fin n
  inj : ∀ i j, vertex i=vertex j → i=j
  step : ∀ i, T.adj (vertex (P.edge i).1) (vertex (P.edge i).2)=true

def PatternMap.Covers {n T P} (M : @PatternMap n T P) (x : Fin n) := ∃ i, M.vertex i=x

private theorem finCount {a b} (v : Fin a → Fin b) (inj : ∀ i j, v i=v j → i=j) : a≤b := by
  have nd : ((List.finRange a).map v).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h (inj _ _ e))
  simpa using nd.length_le_of_subset (l₂:=List.finRange b) (fun _ _ => List.mem_finRange _)

theorem PatternMap.realizes {n T P} (M : @PatternMap n T P) (full : ∀ x, M.Covers x)
    {z} (L : RootedLabeling { P with root := z }) : RealizesPattern T P := by
  let idx := fun x => Classical.choose (full x)
  have right (x) : M.vertex (idx x)=x := Classical.choose_spec (full x)
  have left (i) : idx (M.vertex i)=i := M.inj _ _ (right _)
  have inj (u v) (h : idx u=idx v) := (right u).symm.trans ((congrArg M.vertex h).trans (right v))
  have size : n=P.size+1 := Nat.le_antisymm (finCount _ inj) (finCount _ M.inj)
  let edge (i : Fin P.size) :=
    let u := M.vertex (P.edge i).1
    let v := M.vertex (P.edge i).2
    if u.val<v.val then (u,v) else (v,u)
  have isEdge (i : Fin P.size) : edge i ∈ T.edges := by
    let u := M.vertex (P.edge i).1; let v := M.vertex (P.edge i).2
    have step : T.adj u v=true := M.step i
    have diff : u.val≠v.val := by
      intro e; have h : u=v := Fin.ext e; rw [h,T.loopless] at step; contradiction
    change (if u.val<v.val then (u,v) else (v,u)) ∈ T.edges
    split <;> simp only [FinTree.edges,edgeList,List.mem_flatMap,List.mem_map]
    · exact ⟨u,List.mem_finRange _,v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp_all⟩,rfl⟩
    · exact ⟨v,List.mem_finRange _,u,List.mem_filter.mpr ⟨List.mem_finRange _,by
        simp [show v.val<u.val by omega,T.symm v u,step]⟩,rfl⟩
  let label (v : Fin n) := (L.label (idx v)).val
  have weight (i : Fin P.size) : edgeWeight label (edge i)=
      edgeWeight (fun x => (L.label x).val) (P.edge i) := by
    dsimp only [edge,edgeWeight,label]; split <;> simp only [left]
    · unfold absDiff; split <;> split <;> omega
  have sep (i j : Fin P.size) (eq : edge i=edge j) : i=j :=
    L.distinct i j ((weight i).symm.trans ((congrArg (edgeWeight label) eq).trans (weight j)))
  let es := (List.finRange P.size).map edge
  have nd : es.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (sep _ _ eq))
  refine ⟨size,idx,inj,?_⟩
  intro e he
  have hit : e∈es := by
    apply Classical.byContradiction; intro miss
    have lim := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (l₂:=T.edges) (by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h
      · exact he
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact isEdge i)
    have count : T.edges.length=n-1 := T.edgeCount_eq
    simp [es,size,count] at lim; omega
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨i,?_⟩; dsimp only [edge]; split <;> simp [left]

def PatternMap.addLeaf {n T P} (M : @PatternMap n T P) (w : Fin n) (out : ¬M.Covers w)
    (link : T.adj (M.vertex P.root) w=true) : PatternMap T P.addLeaf := by
  let f : Fin (P.size+2) → Fin n := Fin.lastCases w M.vertex
  refine ⟨f,?_,?_⟩
  · intro i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] <;> intro h
    · trivial
    · exact False.elim (out ⟨_,h.symm⟩)
    · exact False.elim (out ⟨_,h⟩)
    · exact congrArg Fin.castSucc (M.inj _ _ h)
  · intro i; induction i using Fin.lastCases with
    | last => simpa [f,RootedPattern.addLeaf] using link
    | cast i => simpa [f,RootedPattern.addLeaf] using M.step i

theorem PatternMap.along {n T A} (M : @PatternMap n T A) {m} (p : T.Chain m)
    (start : M.vertex A.root=p.vertex 0)
    (apart : ∀ i, 0<i.val → ¬M.Covers (p.vertex i)) (k : Nat) (hk : k≤m) :
    ∃ N : PatternMap T (A.addPath k), N.vertex (A.addPath k).root=p.vertex ⟨k,by omega⟩ ∧
      ∀ x, N.Covers x ↔ M.Covers x ∨ ∃ i : Fin (m+1), i.val≤k ∧ p.vertex i=x := by
  induction k with
  | zero =>
    refine ⟨M,start,fun x => ⟨Or.inl,?_⟩⟩
    rintro (h | ⟨i,hi,e⟩)
    · exact h
    · have z : i=0 := Fin.ext (by change i.val=0; omega)
      subst i; exact ⟨A.root,start.trans e⟩
  | succ k ih =>
    obtain ⟨N,tip,cover⟩ := ih (by omega)
    let i : Fin m := ⟨k,by omega⟩
    let w := p.vertex i.succ
    have miss : ¬N.Covers w := by
      intro h; rcases (cover w).mp h with h | ⟨j,b,e⟩
      · exact apart i.succ (by simp) h
      · have z := congrArg Fin.val (p.inj _ _ e); change j.val=k+1 at z; omega
    have link : T.adj (N.vertex (A.addPath k).root) w=true := tip ▸ p.step i
    let F := N.addLeaf w miss link
    refine ⟨F,by simp [F,PatternMap.addLeaf,RootedPattern.addPath,RootedPattern.addLeaf,w,i],?_⟩
    intro x
    have c : F.Covers x ↔ N.Covers x ∨ w=x := by
      constructor
      · rintro ⟨j,h⟩; induction j using Fin.lastCases with
        | last => exact Or.inr (by simpa [F,PatternMap.addLeaf] using h)
        | cast j => exact Or.inl ⟨j,by simpa [F,PatternMap.addLeaf] using h⟩
      · rintro (⟨j,h⟩ | h)
        · exact ⟨j.castSucc,by simpa [F,PatternMap.addLeaf] using h⟩
        · exact ⟨Fin.last _,by simpa [F,PatternMap.addLeaf] using h⟩
    apply c.trans; rw [cover]
    constructor
    · rintro ((h | ⟨j,b,e⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j,by omega,e⟩
      · exact Or.inr ⟨i.succ,Nat.le_refl _,h⟩
    · rintro (h | ⟨j,b,e⟩)
      · exact Or.inl (Or.inl h)
      · by_cases h : j.val≤k
        · exact Or.inl (Or.inr ⟨j,h,e⟩)
        · have z : j=i.succ := Fin.ext (by change j.val=k+1; omega)
          exact Or.inr ((congrArg p.vertex z.symm).trans e)

def PatternMap.zeroFirst {n T P} (M : @PatternMap n T P) : PatternMap T P.zeroFirst :=
  ⟨fun v => M.vertex (swapRoot P v),fun i j e => by
    have h := congrArg (swapRoot P) (M.inj _ _ e); simpa only [swapTwice] using h,
    fun i => by simpa only [RootedPattern.zeroFirst,swapTwice] using M.step i⟩

theorem PatternMap.join {n T A B} (L : @PatternMap n T A) (R : PatternMap T B)
    (u : Fin (A.size+1)) (same : L.vertex u=R.vertex 0)
    (common : ∀ i j, L.vertex i=R.vertex j → j=0) :
    ∃ M : PatternMap T (A.joinAt B u), ∀ x, M.Covers x ↔ L.Covers x ∨ R.Covers x := by
  let f (v : Fin (A.size+B.size+1)) := if h : v.val≤A.size then L.vertex ⟨v.val,by omega⟩
    else R.vertex ⟨v.val-A.size,by have := v.isLt; omega⟩
  have l (i) : f (leftVertex A B i)=L.vertex i := by
    simp [f,leftVertex,Nat.le_of_lt_succ i.isLt]
  have r (j) : f (rightVertex A B u j)=R.vertex j := by
    by_cases z : j.val=0
    · have e : j=0 := Fin.ext z; subst j; simpa [rightVertex,l] using same
    · simp [f,rightVertex,z,show ¬ A.size+j.val≤A.size by omega]
  let M : PatternMap T (A.joinAt B u) := by
    refine ⟨f,?_,?_⟩
    · intro i j h; apply Fin.ext
      have hi : i.val<A.size+B.size+1 := i.isLt
      have hj : j.val<A.size+B.size+1 := j.isLt
      unfold f at h
      split at h <;> split at h
      · have e := congrArg Fin.val (L.inj _ _ h); exact e
      · have e := congrArg Fin.val (common _ _ h); simp only [Fin.val_zero] at e; omega
      · have e := congrArg Fin.val (common _ _ h.symm); simp only [Fin.val_zero] at e; omega
      · have e := congrArg Fin.val (R.inj _ _ h); dsimp only at e; omega
    · intro i; dsimp only [RootedPattern.joinAt]; split <;> simp only [l,r] <;> first | apply L.step | apply R.step
  refine ⟨M,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,h⟩; change f i=x at h; unfold f at h; split at h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨leftVertex A B i,(l i).trans h⟩
    · exact ⟨rightVertex A B u j,(r j).trans h⟩

theorem PatternMap.bridge {n T A B} (L : @PatternMap n T A) (R : PatternMap T B)
    (u : Fin (A.size+1)) (v : Fin (B.size+1)) (link : T.adj (L.vertex u) (R.vertex v)=true)
    (apart : ∀ i j, L.vertex i≠R.vertex j) :
    ∃ M : PatternMap T (A.bridge B u v), ∀ x, M.Covers x ↔ L.Covers x ∨ R.Covers x := by
  let f : Fin ((A.size+1)+(B.size+1)) → Fin n := Fin.addCases L.vertex R.vertex
  let M : PatternMap T (A.bridge B u v) := by
    refine ⟨f,?_,?_⟩
    · intro i j; induction i using (Fin.addCases (m:=A.size+1) (n:=B.size+1)) <;>
        induction j using (Fin.addCases (m:=A.size+1) (n:=B.size+1)) <;>
        simp only [f,Fin.addCases_left,Fin.addCases_right] <;> intro h
      · exact congrArg (Fin.castAdd _) (L.inj _ _ h)
      · exact False.elim (apart _ _ h)
      · exact False.elim (apart _ _ h.symm)
      · exact congrArg (Fin.natAdd _) (R.inj _ _ h)
    · intro i; induction i using (Fin.addCases (m:=A.size+1) (n:=B.size)) with
      | left i =>
        induction i using Fin.lastCases with
        | last => simpa only [RootedPattern.bridge,Fin.addCases_left,Fin.lastCases_last,f,
                    Fin.addCases_right] using link
        | cast i => simpa only [RootedPattern.bridge,Fin.addCases_left,Fin.lastCases_castSucc,f] using L.step i
      | right i => simpa only [RootedPattern.bridge,Fin.addCases_right,f] using R.step i
  refine ⟨M,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,h⟩; induction i using (Fin.addCases (m:=A.size+1) (n:=B.size+1)) with
    | left i => exact Or.inl ⟨i,by simpa [M,f] using h⟩
    | right i => exact Or.inr ⟨i,by simpa [M,f] using h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨i.castAdd (B.size+1),by simpa [M,f] using h⟩
    · exact ⟨Fin.natAdd (A.size+1) j,by simpa [M,f] using h⟩

end GracefulTrees
