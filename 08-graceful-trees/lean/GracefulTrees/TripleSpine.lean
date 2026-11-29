import GracefulTrees.DoubleExtraction

namespace GracefulTrees

private theorem least {p : Nat → Prop} (i : Nat) (h : p i) :
    ∃ j, p j ∧ ∀ k, k<j → ¬p k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ k, k<i ∧ p k
    · obtain ⟨k,lt,hit⟩ := earlier; exact ih _ lt hit
    · exact ⟨i,h,fun k lt hit => earlier ⟨k,lt,hit⟩⟩

private theorem appendChain {n q m} {T : FinTree n} (P : T.Chain q) (Q : T.Chain m)
    (hub : P.vertex (Fin.last q)=Q.vertex 0)
    (apart : ∀ i j, P.vertex i=Q.vertex j → i.val=q) :
    ∃ R : T.Chain (q+m), (∀ i, ∃ k, R.vertex k=P.vertex i) ∧ (∀ j, ∃ k, R.vertex k=Q.vertex j) := by
  let f (k : Fin (q+m+1)) := if h : k.val≤q then P.vertex ⟨k.val,by omega⟩
    else Q.vertex ⟨k.val-q,by have := k.isLt; omega⟩
  let R : T.Chain (q+m) := by
    refine ⟨f,?_,?_⟩
    · intro i j eq; apply Fin.ext
      have cross (s : Fin (q+1)) (t : Fin (m+1)) (h : P.vertex s=Q.vertex t) : t.val=0 := by
        have z : s=Fin.last q := Fin.ext (apart _ _ h)
        subst s; exact congrArg Fin.val (Q.inj _ _ (h.symm.trans hub))
      unfold f at eq; split at eq <;> split at eq
      · have h := congrArg Fin.val (P.inj _ _ eq); exact h
      · have h := cross _ _ eq; dsimp only at h; omega
      · have h := cross _ _ eq.symm; dsimp only at h; omega
      · have h := congrArg Fin.val (Q.inj _ _ eq); dsimp only at h; omega
    · intro i; have hi := i.isLt
      simp only [f,Fin.val_castSucc,Fin.val_succ]; split <;> split
      · exact P.step ⟨i.val,by omega⟩
      · have eq : i.val=q := by omega
        have z : (⟨i.val,by omega⟩ : Fin (q+1))=Fin.last q := Fin.ext eq
        rw [z,hub]; have hm : 0<m := by omega
        have y : (⟨i.val+1-q,by omega⟩ : Fin (m+1))=(⟨0,hm⟩ : Fin m).succ := Fin.ext (by change i.val+1-q=1; omega)
        rw [y]; exact Q.step ⟨0,hm⟩
      · omega
      · let j : Fin m := ⟨i.val-q,by omega⟩
        rw [show (⟨i.val+1-q,by omega⟩ : Fin (m+1))=j.succ from Fin.ext (by dsimp [j]; omega)]
        exact Q.step j
  refine ⟨R,?_,?_⟩
  · intro i; exact ⟨⟨i.val,by have := i.isLt; omega⟩,by simp [R,f,Nat.le_of_lt_succ i.isLt]⟩
  · intro j; refine ⟨⟨q+j.val,by have := j.isLt; omega⟩,?_⟩
    by_cases z : j.val=0
    · have eq : j=0 := Fin.ext z; subst j; simpa [R,f,Fin.last] using hub
    · simp [R,f,show ¬q+j.val≤q by omega]

private def reverseChain {n q} {T : FinTree n} (P : T.Chain q) : T.Chain q :=
  ⟨fun i => P.vertex i.rev,fun _ _ h => by have e := congrArg Fin.rev (P.inj _ _ h); simpa using e,
    fun i => by rw [T.symm]; simpa [Fin.rev_succ,Fin.rev_castSucc] using P.step i.rev⟩

/-- Three specified vertices lie on a single simple path when every other vertex
has degree at most two. An off-path attachment in the interior would be a fourth hub. -/
theorem FinTree.three_on_chain {n} (T : FinTree n) (u v w : Fin n)
    (other : ∀ x, x≠u → x≠v → x≠w → T.deg x≤2) :
    ∃ q, ∃ P : T.Chain q, (∃ i, P.vertex i=u) ∧ (∃ i, P.vertex i=v) ∧ ∃ i, P.vertex i=w := by
  obtain ⟨q,P,start,tip⟩ := T.chain_between u v
  by_cases on : ∃ i, P.vertex i=w
  · exact ⟨q,P,⟨0,start⟩,⟨Fin.last q,tip⟩,on⟩
  obtain ⟨m,Q,initial,finish⟩ := T.chain_between w u
  let hits (k : Nat) := ∃ (hk : k≤m) (i : Fin (q+1)), Q.vertex ⟨k,by omega⟩=P.vertex i
  obtain ⟨k,⟨hk,i,meet⟩,minimal⟩ := least (p:=hits) m ⟨Nat.le_refl _,0,finish.trans start.symm⟩
  have pos : 0<k := by
    by_cases z : k=0
    · subst k; exact False.elim (on ⟨i,meet.symm.trans initial⟩)
    · omega
  have ends : i.val=0 ∨ i.val=q := by
    by_cases z : i.val=0
    · exact Or.inl z
    by_cases l : i.val=q
    · exact Or.inr l
    have hi := i.isLt
    let a : Fin q := ⟨i.val-1,by omega⟩
    let b : Fin q := ⟨i.val,by omega⟩
    let g : Fin m := ⟨k-1,by omega⟩
    have p := P.step a; rw [show a.succ=i from Fin.ext (by dsimp [a]; omega),T.symm] at p
    have f := P.step b
    have e := Q.step g
    rw [T.symm,show g.succ=(⟨k,by omega⟩ : Fin (m+1)) from Fin.ext (by dsimp [g]; omega),meet] at e
    have off (j) : P.vertex j≠Q.vertex g.castSucc := by
      intro h; exact minimal (k-1) (by omega) ⟨by omega,j,h.symm⟩
    have dis : P.vertex a.castSucc≠P.vertex b.succ := by
      intro h; have y := congrArg Fin.val (P.inj _ _ h); change i.val-1=i.val+1 at y; omega
    have deg := T.three_neighbors p f e dis (off _) (off _)
    have hu : P.vertex i≠u := fun h => z (congrArg Fin.val (P.inj i 0 (h.trans start.symm)))
    have hv : P.vertex i≠v := fun h => l (congrArg Fin.val (P.inj i (Fin.last q) (h.trans tip.symm)))
    have hw : P.vertex i≠w := fun h => on ⟨i,h⟩
    have := other _ hu hv hw; omega
  let lift (j : Fin (k+1)) : Fin (m+1) := ⟨j.val,by have := j.isLt; omega⟩
  let initialBlock : T.Chain k := ⟨fun j => Q.vertex (lift j),fun a b h => by
    have e := congrArg Fin.val (Q.inj _ _ h); exact Fin.ext e,
    fun j => Q.step ⟨j.val,by have := j.isLt; omega⟩⟩
  have apart (j l) (h : initialBlock.vertex j=P.vertex l) : j.val=k := by
    have small := j.isLt
    by_cases e : j.val=k
    · exact e
    · exact False.elim (minimal j (by omega) ⟨by omega,l,h⟩)
  rcases ends with e | e
  · have eq : i=0 := Fin.ext e; subst i
    obtain ⟨R,l,r⟩ := appendChain initialBlock P meet apart
    exact ⟨_,R,(r 0).imp (fun _ h => h.trans start),(r (Fin.last q)).imp (fun _ h => h.trans tip),
      (l 0).imp (fun _ h => h.trans initial)⟩
  · have eq : i=Fin.last q := Fin.ext e; subst i
    obtain ⟨R,l,r⟩ := appendChain initialBlock (reverseChain P) (by simpa [reverseChain,initialBlock,lift] using meet)
      (fun j l h => apart j l.rev h)
    exact ⟨_,R,(r (Fin.last q)).imp (fun _ h => (by simpa [reverseChain] using h : _=P.vertex 0).trans start),
      (r 0).imp (fun _ h => (by simpa [reverseChain] using h : _=P.vertex (Fin.last q)).trans tip),
      (l 0).imp (fun _ h => h.trans initial)⟩

end GracefulTrees

namespace GracefulTrees

/-- Construct a path containing every branch vertex for a numbered tree with at
most five leaves. The attached arms recover every remaining vertex and its depth. -/
theorem FinTree.extract_five_leaf_spine {n} (T : FinTree n) (hn : 1≤n) (leaf : T.leafCount≤5) :
    ∃ m, ∃ P : T.Chain m, ∃ D : FinTree.SpineArms P,
      (∀ x, 3≤T.deg x → ∃ i, P.vertex i=x) ∧ (∀ x, ∃ i, (D.arms i).Covers x) ∧
      (∀ i j k, j<k → (D.arms i).length j≤(D.arms i).length k) := by
  let bs := (List.finRange n).filter (fun v => decide (3≤T.deg v))
  have big (v) : v∈bs ↔ 3≤T.deg v := by simp [bs]
  have len : bs.length≤3 := by
    by_cases min : 2≤n
    · have h := T.five_leaf_branch_degrees min leaf
      change bs.map T.deg ∈ _ at h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;>
        have e := congrArg List.length h <;> simp only [List.length_map,List.length_cons,List.length_nil] at e <;> omega
    · have h := List.length_filter_le (fun v => decide (3≤T.deg v)) (List.finRange n)
      change bs.length≤(List.finRange n).length at h; simp at h; omega
  have cap (x : Fin n) : T.deg x≤5 := by
    by_cases min : 2≤n
    · by_cases branch : 3≤T.deg x
      · have hd : T.deg x∈T.branchDegrees := List.mem_map.mpr ⟨_,(big x).mpr branch,rfl⟩
        have h := T.five_leaf_branch_degrees min leaf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h <;> simp [h] at hd <;> omega
      · omega
    · have h := List.length_filter_le (T.adj x) (List.finRange n)
      change T.deg x≤(List.finRange n).length at h; simp at h; omega
  have choose : ∃ m, ∃ P : T.Chain m, ∀ x∈bs, ∃ i, P.vertex i=x := by
    cases e : bs with
    | nil =>
      let root : Fin n := ⟨0,by omega⟩
      obtain ⟨m,P,_,_⟩ := T.chain_between root root
      exact ⟨_,P,by simp⟩
    | cons u xs =>
      cases xs with
      | nil =>
        obtain ⟨m,P,a,_⟩ := T.chain_between u u
        exact ⟨_,P,by intro x h; simpa using (show ∃ i, P.vertex i=x from ⟨0,a.trans (by simpa using (List.mem_singleton.mp h).symm)⟩)⟩
      | cons v ys =>
        cases ys with
        | nil =>
          obtain ⟨m,P,a,b⟩ := T.chain_between u v
          refine ⟨_,P,?_⟩; intro x h; simp at h; rcases h with rfl | rfl
          · exact ⟨0,a⟩
          · exact ⟨Fin.last _,b⟩
        | cons w zs =>
          have empty : zs=[] := by rw [e] at len; simp_all
          subst zs
          obtain ⟨m,P,a,b,c⟩ := T.three_on_chain u v w (by
            intro x nu nv nw; have h := big x; simp [e,nu,nv,nw] at h; omega)
          refine ⟨_,P,?_⟩; intro x h; simp at h; rcases h with rfl | rfl | rfl <;> assumption
  obtain ⟨m,P,contains⟩ := choose
  obtain ⟨D,full,sort⟩ := T.sorted_spine_arms P (fun i => cap _) (by
    intro x off; by_cases h : 3≤T.deg x
    · obtain ⟨i,e⟩ := contains _ ((big x).mpr h); exact False.elim (off i e)
    · omega)
  exact ⟨_,P,D,fun x h => contains x ((big x).mpr h),full,sort⟩

end GracefulTrees
