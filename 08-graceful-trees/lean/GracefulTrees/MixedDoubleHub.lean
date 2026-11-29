import GracefulTrees.DoubleExtraction
import GracefulTrees.PatternMap
import GracefulTrees.TwoShortInternal

namespace GracefulTrees

private theorem slots (j : Fin 5) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +revert

private structure Place where
  base : Nat
  arm : Fin 5
  depth : Nat

private def Place.trunk (p : Place) (m : Nat) : Fin (m+1) := Fin.ofNat (m+1) p.base
private def Place.value {n m T P} (D : @FinTree.SpineArms n m T P) (p : Place) :=
  (D.arms (p.trunk m)).vertex p.arm p.depth
private def Place.valid {n m T P} (D : @FinTree.SpineArms n m T P) (p : Place) :=
  p.base≤m ∧ p.depth≤(D.arms (p.trunk m)).length p.arm
private def Place.same (p q : Place) := p.base=q.base ∧ p.depth=q.depth ∧ (p.depth=0 ∨ p.arm=q.arm)

private theorem trunkVal (p : Place) (m : Nat) (h : p.base≤m) : (p.trunk m).val=p.base := by
  simp [Place.trunk,Fin.ofNat,Nat.mod_eq_of_lt (show p.base<m+1 by omega)]

private theorem identifies {n m T P} (D : @FinTree.SpineArms n m T P) {p q : Place}
    (a : p.valid D) (b : q.valid D) (eq : p.value D=q.value D) : p.same q := by
  have row := D.disjoint (p.trunk m) (q.trunk m) _ ⟨p.arm,p.depth,a.2,eq⟩ ⟨q.arm,q.depth,b.2,rfl⟩
  have first := congrArg Fin.val row; rw [trunkVal _ _ a.1,trunkVal _ _ b.1] at first
  have aa := a.2; unfold Place.value at eq; rw [row] at aa eq
  exact ⟨first,(D.arms _).inj _ _ _ _ aa b.2 eq⟩

private def Place.next (p q : Place) :=
  (p.base=q.base ∧ (p.depth=0 ∨ q.depth=0 ∨ p.arm=q.arm) ∧
    (p.depth+1=q.depth ∨ q.depth+1=p.depth)) ∨
  (p.depth=0 ∧ q.depth=0 ∧ (p.base+1=q.base ∨ q.base+1=p.base))

private theorem connectedPlaces {n m T P} (D : @FinTree.SpineArms n m T P) {p q : Place}
    (a : p.valid D) (b : q.valid D) (next : p.next q) : T.adj (p.value D) (q.value D)=true := by
  have along {p q : Place} (a : p.valid D) (b : q.valid D) (base : p.base=q.base)
      (arm : p.depth=0 ∨ p.arm=q.arm) (depth : p.depth+1=q.depth) :
      T.adj (p.value D) (q.value D)=true := by
    have row : p.trunk m=q.trunk m := Fin.ext (by rw [trunkVal _ _ a.1,trunkVal _ _ b.1,base])
    unfold Place.value; rw [row,← depth]
    have step := (D.arms (q.trunk m)).step q.arm p.depth (by have h := b.2; omega)
    rcases arm with z | eq
    · rw [z] at step ⊢; simpa only [FinTree.StarEmbedding.atHub] using step
    · rwa [eq]
  have forward {p q : Place} (a : p.valid D) (b : q.valid D)
      (z : p.depth=0) (y : q.depth=0) (k : p.base+1=q.base) :
      T.adj (p.value D) (q.value D)=true := by
    let i : Fin m := ⟨p.base,by have h := b.1; omega⟩
    have x : p.trunk m=i.castSucc := Fin.ext (trunkVal _ _ a.1)
    have v : q.trunk m=i.succ := Fin.ext ((trunkVal _ _ b.1).trans k.symm)
    simpa [Place.value,z,y,FinTree.StarEmbedding.atHub,x,v] using P.step i
  rcases next with ⟨base,arm,d | d⟩ | ⟨z,y,d | d⟩
  · exact along a b base (by rcases arm with h | h | h <;> omega) d
  · rw [T.symm]; apply along b a base.symm _ d
    rcases arm with h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr h.symm
  · exact forward a b z y d
  · rw [T.symm]; exact forward b a y z d

private def outer (a i : Nat) : Place :=
  if i≤a then ⟨0,2,a-i⟩ else ⟨0,4,i-a⟩

private def broom (m b i : Nat) : Place :=
  if i≤b then ⟨0,3,b-i⟩ else if i≤b+m then ⟨i-b,0,0⟩
  else if i≤b+m+2 then ⟨m,3,i-(b+m)⟩ else ⟨m,4,i-(b+m+2)⟩

private theorem outerInj (a i j : Nat) (eq : (outer a i).same (outer a j)) : i=j := by
  unfold Place.same outer at eq; (repeat' split at eq) <;> simp at eq <;> omega

private theorem broomInj (m b i j : Nat) (hm : 0<m) (eq : (broom m b i).same (broom m b j)) : i=j := by
  unfold Place.same broom at eq; (repeat' split at eq) <;> simp at eq <;> omega

private theorem overlap (m b a i j : Nat) (hm : 0<m) (eq : (outer a i).same (broom m b j)) :
    j=b := by
  unfold Place.same broom outer at eq; (repeat' split at eq) <;> simp at eq <;> omega

private theorem outerStep (a i : Nat) : (outer a i).next (outer a (i+1)) := by
  unfold Place.next outer; (repeat' split) <;> simp <;> omega

private theorem broomStep (m b i : Nat) (hm : 0<m) (hi : i<b+m+4) :
    (broom m b (TwoShortInternal.parent (b+m) i)).next (broom m b (i+1)) := by
  unfold TwoShortInternal.parent; split
  · rename_i e; subst i; simp [Place.next,broom,show ¬b+m≤b by omega,
      show ¬b+m+2+1≤b by omega,show ¬b+m+2+1≤b+m by omega] <;> omega
  · unfold Place.next broom; (repeat' split) <;> simp <;> omega

/-- Attach a regular pair at the internally zero-labeled vertex of the two-short-arm spider. -/
theorem graceful_mixed_double_hub {n m T P} (D : @FinTree.SpineArms n m T P) (hm : 0<m)
    (full : ∀ x, ∃ i, (D.arms i).Covers x)
    (inside : ∀ i j, 0<i.val ∧ i.val<m → (D.arms i).length j=0)
    (emptyL : ∀ j : Fin 5, j.val<2 → (D.arms 0).length j=0)
    (emptyR : ∀ j : Fin 5, j.val<3 → (D.arms (Fin.last m)).length j=0)
    (r3 : (D.arms (Fin.last m)).length 3=2) (r4 : (D.arms (Fin.last m)).length 4=2)
    (nonTwo : (D.arms 0).length 2≠2 ∨ (D.arms 0).length 4≠2) : IsGraceful T := by
  let a := (D.arms 0).length 2; let b := (D.arms 0).length 3; let c := (D.arms 0).length 4
  have tr0 (j : Fin 5) (t : Nat) : (Place.mk 0 j t).trunk m=0 := Fin.ext (by simp [Place.trunk,Fin.ofNat])
  have trm (j : Fin 5) (t : Nat) : (Place.mk m j t).trunk m=Fin.last m :=
    Fin.ext (trunkVal _ _ (Nat.le_refl _))
  have ov (i : Nat) (hi : i≤a+c) : (outer a i).valid D := by
    unfold outer; split <;> unfold Place.valid <;> rw [tr0] <;> dsimp only [] <;> dsimp [a,c] at * <;> omega
  have bv (i : Nat) (hi : i≤b+m+4) : (broom m b i).valid D := by
    unfold broom; (repeat' split) <;> unfold Place.valid <;> (try rw [tr0]) <;> (try rw [trm]) <;> dsimp only [] <;> dsimp [b] at * <;> omega
  let A := junctionPath a c
  let B := two_short_spider m b
  let L : PatternMap T A := by
    refine ⟨fun i => (outer a i).value D,?_,?_⟩
    · intro i j eq; exact Fin.ext (outerInj _ _ _ (identifies D (ov _ (Nat.le_of_lt_succ i.isLt))
        (ov _ (Nat.le_of_lt_succ j.isLt)) eq))
    · intro i; have h : i.val<a+c := i.isLt
      exact connectedPlaces D (ov i (by omega)) (ov (i.val+1) (by omega)) (outerStep a i)
  let R : PatternMap T B := by
    refine ⟨fun i => (broom m b i).value D,?_,?_⟩
    · intro i j eq; exact Fin.ext (broomInj _ _ _ _ hm (identifies D (bv _ (Nat.le_of_lt_succ i.isLt))
        (bv _ (Nat.le_of_lt_succ j.isLt)) eq))
    · intro i; have h : i.val<b+m+4 := i.isLt
      exact connectedPlaces D (bv (TwoShortInternal.parent (b+m) i.val) (by unfold TwoShortInternal.parent; split <;> omega))
        (bv (i.val+1) (by omega)) (broomStep m b i hm h)
  have shared : L.vertex A.root=R.vertex B.root := by
    change (outer a a).value D=(broom m b b).value D
    simp [Place.value,outer,broom,tr0,FinTree.StarEmbedding.atHub]
  have common (i j) (h : L.vertex i=R.vertex j) : j=B.root :=
    Fin.ext (overlap _ _ _ _ _ hm (identifies D (ov _ (Nat.le_of_lt_succ i.isLt))
      (bv _ (Nat.le_of_lt_succ j.isLt)) h))
  have vl (j : Fin 5) (t : Nat) : (Place.mk 0 j t).value D=(D.arms 0).vertex j t := by
    unfold Place.value; rw [tr0]
  have vr (j : Fin 5) (t : Nat) : (Place.mk m j t).value D=(D.arms (Fin.last m)).vertex j t := by
    unfold Place.value; rw [trm]
  have covered (x : Fin n) : L.Covers x ∨ R.Covers x := by
    obtain ⟨i,j,t,ht,h⟩ := full x
    by_cases base : i=0
    · subst i
      by_cases z : t=0
      · subst t; left; refine ⟨A.root,?_⟩
        simpa [L,A,junctionPath,outer,vl,FinTree.StarEmbedding.atHub] using h
      have opts := slots j
      rcases opts with rfl | rfl | rfl | rfl | rfl
      · have := emptyL 0 (by decide); omega
      · have := emptyL 1 (by decide); omega
      · left; refine ⟨⟨a-t,by change a-t<a+c+1; omega⟩,?_⟩
        change (outer a (a-t)).value D=x; simpa [outer,vl,show a-(a-t)=t by dsimp [a]; omega] using h
      · right; refine ⟨⟨b-t,by change b-t<b+m+5; omega⟩,?_⟩
        change (broom m b (b-t)).value D=x
        simpa [broom,vl,show b-(b-t)=t by dsimp [b]; omega] using h
      · left; refine ⟨⟨a+t,by change a+t<a+c+1; dsimp [c]; omega⟩,?_⟩
        change (outer a (a+t)).value D=x; simpa [outer,vl,show ¬a+t≤a by omega] using h
    by_cases last : i=Fin.last m
    · subst i
      by_cases z : t=0
      · subst t; right; refine ⟨⟨b+m,by change b+m<b+m+5; omega⟩,?_⟩
        change (broom m b (b+m)).value D=x
        simpa [broom,vr,show ¬b+m≤b by omega,FinTree.StarEmbedding.atHub] using h
      have opts := slots j
      rcases opts with rfl | rfl | rfl | rfl | rfl
      · have := emptyR 0 (by decide); omega
      · have := emptyR 1 (by decide); omega
      · have := emptyR 2 (by decide); omega
      · right; refine ⟨⟨b+m+t,by change b+m+t<b+m+5; omega⟩,?_⟩
        change (broom m b (b+m+t)).value D=x
        simpa [broom,vr,show ¬b+m+t≤b by omega,show ¬b+m+t≤b+m by omega,
          show b+m+t≤b+m+2 by omega] using h
      · right; refine ⟨⟨b+m+2+t,by change b+m+2+t<b+m+5; omega⟩,?_⟩
        change (broom m b (b+m+2+t)).value D=x
        simpa [broom,vr,show ¬b+m+2+t≤b by omega,show ¬b+m+2+t≤b+m by omega,
          show ¬b+m+2+t≤b+m+2 by omega] using h
    · have hi : 0<i.val ∧ i.val<m := by
        have := i.isLt; have nz : i.val≠0 := fun h => base (Fin.ext h)
        have nl : i.val≠m := fun h => last (Fin.ext h)
        omega
      have e := inside i j hi; have z : t=0 := by omega
      subst t; right; refine ⟨⟨b+i.val,by change b+i.val<b+m+5; omega⟩,?_⟩
      change (broom m b (b+i.val)).value D=x
      have eq : (Place.mk i.val 0 0).trunk m=i := Fin.ext (trunkVal _ _ (Nat.le_of_lt_succ i.isLt))
      simpa [broom,Place.value,show ¬b+i.val≤b by omega,show b+i.val≤b+m by omega,eq,
        FinTree.StarEmbedding.atHub] using h
  let W := R.zeroFirst
  have zero : W.vertex 0=R.vertex B.root := by
    change R.vertex (swapRoot B 0)=_; by_cases e : (0 : Fin (B.size+1))=B.root <;> simp [swapRoot,e]
  have common' (i j) (h : L.vertex i=W.vertex j) : j=0 := by
    have a := common i (swapRoot B j) h
    have s := congrArg (swapRoot B) a; rw [swapTwice] at s; simpa [swapRoot] using s
  obtain ⟨J,image⟩ := L.join W A.root (shared.trans zero.symm) common'
  have fullJ x : J.Covers x := by
    apply (image _).mpr; rcases covered x with h | ⟨j,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨swapRoot B j,by change R.vertex (swapRoot B (swapRoot B j))=x; rwa [swapTwice]⟩
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero a c nonTwo
  obtain ⟨G⟩ := two_short_spider_internal_zero m b hm
  obtain ⟨z,⟨label⟩⟩ := zero_alpha_join_labeling F G.zeroFirst k C rfl
  exact graceful_of_realizesPattern label (J.realizes fullJ label)

end GracefulTrees
