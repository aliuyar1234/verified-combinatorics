import GracefulTrees.PathArithmetic
import GracefulTrees.ThreeEqualArms
import GracefulTrees.BridgeJoin

namespace GracefulTrees
open PathArithmetic

private def parent (a b i : Nat) := if i=a ∨ i=a+b then 0 else i
private def armWeight (a b : Nat) (f : Seq) (i : Nat) :=
  absDiff (f (parent a b i)) (f (i+1))

private structure Core (a b s : Nat) (f : Seq) : Prop where
  bound : ∀ i, i≤a+b+s → f i≤a+b+s
  inj : ∀ i j, i≤a+b+s → j≤a+b+s → f i=f j → i=j
  zero : f 0=0
  pos : ∀ i, i<a+b+s → 0<armWeight a b f i
  distinct : ∀ i j, i<a+b+s → j<a+b+s → armWeight a b f i=armWeight a b f j → i=j

private theorem Core.labeling {a b s f} (F : Core a b s f) :
    Nonempty (RootedLabeling (threeArmSpider a b s)) := by
  let l (v : Fin (a+b+s+1)) : Fin (a+b+s+1) := ⟨f v.val,Nat.lt_succ_of_le
    (F.bound _ (Nat.le_of_lt_succ v.isLt))⟩
  have w (i : Fin (a+b+s)) :
      edgeWeight (fun v => (l v).val) ((threeArmSpider a b s).edge i) = armWeight a b f i := by
    simp only [edgeWeight,armWeight,parent,l,Fin.val_succ]; split <;> rfl
  refine ⟨⟨l,?_,Fin.ext F.zero,?_,?_⟩⟩
  · intro i j eq; exact Fin.ext (F.inj _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (congrArg Fin.val eq))
  · intro i; rw [w]; exact F.pos _ i.isLt
  · intro i j eq; rw [w,w] at eq; exact Fin.ext (F.distinct _ _ i.isLt j.isLt eq)

private theorem grow {a b s m c f g} (F : Core a b s f) (G : Good m g)
    (cut : ∀ i, i<a+b+s → Cross c (f (parent a b i)) (f (i+1)))
    (hc : c≤a+b+s) (hm : 0<m)
    (link : absDiff (lift c m (f (parent a b (a+b+s)))) (c+1+g 0)=m) :
    Core a b (s+m) (graft (a+b+s+1) m c f g) := by
  let q := a+b+s
  let h := graft (q+1) m c f g
  have par (i : Nat) : parent a b i ≤ i := by unfold parent; split <;> omega
  have old (i : Nat) (hi : i<q) : armWeight a b h i=m+armWeight a b f i := by
    have x := cut i hi
    have p := par i
    simp only [armWeight,h,graft,ite_eq_left (show parent a b i<q+1 by omega),
      ite_eq_left (show i+1<q+1 by omega),lift,absDiff]
    unfold Cross at x; (repeat' split) <;> omega
  have mid : armWeight a b h q=m := by
    have hp := par q
    simpa [armWeight,h,graft,show parent a b q<q+1 by omega,q] using link
  have tail (i : Nat) (hi : q<i) : armWeight a b h i=weight g (i-(q+1)) := by
    have eq : parent a b i=i := by unfold parent; dsimp [q] at hi; split <;> omega
    simp only [armWeight,eq,h,graft,ite_eq_right (show ¬i<q+1 by omega),
      ite_eq_right (show ¬i+1<q+1 by omega),weight,show i+1-(q+1)=i-(q+1)+1 by omega,absDiff]
    split <;> split <;> omega
  have small (i : Nat) (hi : i+1<m) : 0<weight g i ∧ weight g i<m := by
    have := G.bound _ hi; have := G.bound i (by omega)
    have ne : g i≠g (i+1) := fun e => by have := G.inj _ _ (by omega) hi e; omega
    unfold weight absDiff; split <;> omega
  have info (i : Nat) (hi : i<q+m) :
      (i<q ∧ armWeight a b h i=m+armWeight a b f i ∧ 0<armWeight a b f i) ∨
      (i=q ∧ armWeight a b h i=m) ∨
      (q<i ∧ armWeight a b h i=weight g (i-(q+1)) ∧
        0<weight g (i-(q+1)) ∧ weight g (i-(q+1))<m) := by
    by_cases l : i<q
    · exact Or.inl ⟨l,old _ l,F.pos _ l⟩
    · by_cases e : i=q
      · exact Or.inr (Or.inl ⟨e,e ▸ mid⟩)
      · exact Or.inr (Or.inr ⟨by omega,tail _ (by omega),small _ (by omega)⟩)
  change Core a b (s+m) h
  constructor
  · intro i hi; by_cases l : i<q+1
    · have := F.bound i (show i≤q by omega)
      simp only [h,graft,ite_eq_left l,lift]; dsimp [q] at *; split <;> omega
    · have := G.bound (i-(q+1)) (by dsimp [q] at *; omega)
      simp only [h,graft,ite_eq_right l]; dsimp [q] at *; omega
  · intro i j hi hj e
    by_cases x : i<q+1 <;> by_cases y : j<q+1 <;>
      simp only [h,graft,x,y,ite_true,ite_false] at e
    · apply F.inj _ _ (show i≤q by omega) (show j≤q by omega)
      unfold lift at e; split at e <;> split at e <;> omega
    · have := G.bound (j-(q+1)) (by dsimp [q] at *; omega); unfold lift at e; split at e <;> omega
    · have := G.bound (i-(q+1)) (by dsimp [q] at *; omega); unfold lift at e; split at e <;> omega
    · have := G.inj (i-(q+1)) (j-(q+1)) (by dsimp [q] at *; omega)
        (by dsimp [q] at *; omega) (by omega); omega
  · simp [h,graft,F.zero,lift]
  · intro i hi; have := info i (by dsimp [q]; omega); omega
  · intro i j hi hj e
    rcases info i (by dsimp [q]; omega) with ⟨x,y,z⟩ | ⟨x,y⟩ | ⟨x,y,z⟩ <;>
      rcases info j (by dsimp [q]; omega) with ⟨u,v,w⟩ | ⟨u,v⟩ | ⟨u,v,w⟩ <;> try omega
    · exact F.distinct _ _ x u (by omega)
    · have := G.distinct (i-(q+1)) (j-(q+1)) (by dsimp [q] at *; omega)
        (by dsimp [q] at *; omega) (by omega); omega

private def reroute (a i : Nat) := if i≤a then a-i else i
private def edgeIndex (a i : Nat) := if i<a then a-1-i else i

private theorem pairCore {a b f k} (F : Good (a+b+1) f) (C : Alpha (a+b+1) f k)
    (zero : f a=0) :
    let h := fun i => f (reroute a i)
    Core a b 0 h ∧ ∀ i, i<a+b → Cross k (h (parent a b i)) (h (i+1)) := by
  let h := fun i => f (reroute a i)
  have indices (i : Nat) (hi : i<a+b) :
      (reroute a (parent a b i)=edgeIndex a i ∧ reroute a (i+1)=edgeIndex a i+1) ∨
      (reroute a (parent a b i)=edgeIndex a i+1 ∧ reroute a (i+1)=edgeIndex a i) := by
    unfold parent reroute edgeIndex; (repeat' split) <;> omega
  have eb (i : Nat) (hi : i<a+b) : edgeIndex a i+1<a+b+1 := by
    unfold edgeIndex; split <;> omega
  have w (i : Nat) (hi : i<a+b) : armWeight a b h i=weight f (edgeIndex a i) := by
    rcases indices i hi with ⟨x,y⟩ | ⟨x,y⟩ <;> simp only [armWeight,h,x,y,weight,absDiff]
    split <;> split <;> omega
  constructor
  · constructor
    · intro i hi; apply Nat.le_of_lt_succ; apply F.bound; unfold reroute; split <;> omega
    · intro i j hi hj eq
      have r (v : Nat) (hv : v≤a+b) : reroute a v<a+b+1 := by unfold reroute; split <;> omega
      have same := F.inj _ _ (r i hi) (r j hj) eq
      unfold reroute at same; split at same <;> split at same <;> omega
    · simpa [reroute] using zero
    · intro i hi; rw [w _ hi]; have s := eb i hi
      have ne : f (edgeIndex a i)≠f (edgeIndex a i+1) := fun eq => by
        have := F.inj _ _ (by omega) s eq; omega
      unfold weight absDiff; split <;> omega
    · intro i j hi hj eq; change armWeight a b h i=armWeight a b h j at eq
      rw [w i hi,w j hj] at eq
      have same := F.distinct _ _ (eb _ hi) (eb _ hj) eq
      unfold edgeIndex at same; split at same <;> split at same <;> omega
  · intro i hi; have c := C _ (eb _ hi)
    rcases indices i hi with ⟨x,y⟩ | ⟨x,y⟩ <;> simp only [x,y]
    · exact c
    · exact c.elim Or.inr Or.inl

private def levelIndex (l v : Nat) :=
  if v=0 then 0 else if v≤l then 3*(v-1)+1
  else if v≤2*l then 3*(v-l-1)+2 else 3*(v-2*l-1)+3

private theorem equalCore (l : Nat) (hl : 0<l) :
    Nonempty (RootedLabeling (threeArmSpider l l l)) := by
  let src := three_equal_arm_hub_zero l
  have bound (v : Nat) (hv : v≤3*l) : levelIndex l v ≤ 3*l := by
    unfold levelIndex; (repeat' split) <;> omega
  have inj (u v : Nat) (eq : levelIndex l u=levelIndex l v) : u=v := by
    unfold levelIndex at eq; (repeat' split at eq) <;> omega
  let vmap (v : Fin (l+l+l+1)) : Fin (3*l+1) := ⟨levelIndex l v.val,
    by have := bound v.val (by have := v.isLt; omega); omega⟩
  have ep (i : Fin (l+l+l)) : 0<levelIndex l (i.val+1) := by
    unfold levelIndex; (repeat' split) <;> omega
  let emap (i : Fin (l+l+l)) : Fin (3*l) := ⟨levelIndex l (i.val+1)-1,by
    have := bound (i.val+1) (by have := i.isLt; omega); have := ep i; omega⟩
  have p (i : Fin (l+l+l)) :
      vmap ((threeArmSpider l l l).edge i).1 = ((threeEqualArms l 0).edge (emap i)).1 := by
    apply Fin.ext
    have hi := i.isLt
    by_cases start : i.val=l ∨ i.val=l+l
    · simp only [start,ite_true,vmap,emap,Fin.val_zero]
      unfold levelIndex; (repeat' split) <;> omega
    · simp only [start,ite_false,vmap,emap,Fin.val_castSucc]
      unfold levelIndex; (repeat' split) <;> omega
  have t (i : Fin (l+l+l)) :
      vmap ((threeArmSpider l l l).edge i).2 = ((threeEqualArms l 0).edge (emap i)).2 := by
    apply Fin.ext
    change levelIndex l (i.val+1)=levelIndex l (i.val+1)-1+1
    have := ep i; omega
  let label (v : Fin (l+l+l+1)) : Fin (l+l+l+1) := ⟨(src.label (vmap v)).val, by
    have h : (src.label (vmap v)).val<3*l+1 := (src.label _).isLt; omega⟩
  have w (i : Fin (l+l+l)) : edgeWeight (fun v => (label v).val) ((threeArmSpider l l l).edge i) =
      edgeWeight (fun v => (src.label v).val) ((threeEqualArms l 0).edge (emap i)) := by
    simp only [edgeWeight,label,p,t]
  refine ⟨⟨label,?_,?_,?_,?_⟩⟩
  · intro i j eq
    have same := congrArg Fin.val eq
    change (src.label (vmap i)).val=(src.label (vmap j)).val at same
    exact Fin.ext (inj _ _ (congrArg Fin.val (src.inj _ _ (Fin.ext same))))
  · apply Fin.ext
    have z : vmap 0 = 0 := Fin.ext (by simp [vmap,levelIndex])
    change (src.label (vmap 0)).val=0
    rw [z]; exact congrArg Fin.val src.zero
  · intro i; rw [w]; exact src.positive _
  · intro i j eq; rw [w,w] at eq
    have h := congrArg Fin.val (src.distinct _ _ eq)
    change levelIndex l (i.val+1)-1 = levelIndex l (j.val+1)-1 at h
    have := ep i; have := ep j
    have := inj (i.val+1) (j.val+1) (by omega)
    exact Fin.ext (by omega)

private def seed (i : Nat) := [0,9,1,7,2,6,3,5,4,8][i]?.getD 0

private theorem seedCore : Core 2 2 5 seed := by
  have valid : (∀ i : Fin 10, seed i≤9) ∧
      (∀ i j : Fin 10, seed i=seed j → i=j) ∧
      (∀ i : Fin 9, 0<armWeight 2 2 seed i) ∧
      (∀ i j : Fin 9, armWeight 2 2 seed i=armWeight 2 2 seed j → i=j) := by decide
  exact ⟨fun i hi => valid.1 ⟨i,by omega⟩,
    fun i j hi hj eq => congrArg Fin.val (valid.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ eq),
    rfl,fun i hi => valid.2.2.1 ⟨i,hi⟩,
    fun i j hi hj eq => congrArg Fin.val (valid.2.2.2 ⟨i,hi⟩ ⟨j,hj⟩ eq)⟩

private theorem twoShort (c : Nat) (hc : 2≤c) : Nonempty (RootedLabeling (threeArmSpider 2 2 c)) := by
  by_cases small : c≤8
  · let d : Fin 20 := ⟨c-1,by omega⟩
    have e : d.val+1=c := by dsimp [d]; omega
    rw [← e]
    exact ⟨bounded_three_arm_hub_zero 1 1 d (by decide) (by change 1≤c-1; omega)⟩
  let m := c-5
  obtain ⟨g,G,h⟩ := ordinaryStart m 3 (by dsimp [m]; omega)
  have C : ∀ i : Fin 9, (seed (parent 2 2 i)≤4 ∧ 4<seed (i.val+1)) ∨
      (seed (i.val+1)≤4 ∧ 4<seed (parent 2 2 i)) := by decide
  have result := grow seedCore G (c:=4) (fun i hi => C ⟨i,hi⟩) (by decide)
    (by dsimp [m]; omega) (by
      change absDiff (lift 4 m 8) (4+1+g 0)=m
      rw [h]; simp [lift,absDiff]; omega)
  have eq : c=5+m := by dsimp [m]; omega
  rw [eq]; exact result.labeling

/-- A hub-zero labeling for three positive arms of arbitrary sorted lengths. -/
theorem three_spider_hub_zero (a b c : Nat) (ha : 0<a) (hab : a≤b) (hbc : b≤c) :
    Nonempty (RootedLabeling (threeArmSpider a b c)) := by
  by_cases eq : a=c
  · have ab : a=b := by omega
    subst b; subst c; exact equalCore a ha
  by_cases two : a=2 ∧ b=2
  · obtain ⟨rfl,rfl⟩ := two; exact twoShort c hbc
  obtain ⟨f,k,F,C,z,small⟩ := junction a b (by omega)
  obtain ⟨core,cross⟩ := pairCore F C z
  obtain ⟨g,G,start⟩ := ordinaryStart c (c-k-1) (by omega)
  have result := grow core G (c:=k) (fun i hi => cross i hi) (by omega) (by omega) (by
    simp [parent,reroute,z,lift,start,absDiff]; omega)
  simpa only [Nat.zero_add] using result.labeling

/-- Empty arms are allowed, so the same join also covers smaller spiders. -/
theorem three_arm_hub_zero_with_empty (a b c : Nat) (hab : a≤b) (hbc : b≤c) :
    Nonempty (RootedLabeling (threeArmSpider a b c)) := by
  by_cases empty : a=0
  · subst a
    by_cases ex : b=2 ∧ c=2
    · obtain ⟨rfl,rfl⟩ := ex
      let f (i : Fin 5) := (#[0,4,1,2,3] : Array (Fin 5))[i.val]!
      exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
    obtain ⟨f,k,F,C,z,_⟩ := junction b c (by omega)
    obtain ⟨G,_⟩ := pairCore F C z
    have same (i : Nat) (hi : i<b+c) : parent 0 b i=parent b c i := by
      unfold parent; (repeat' split) <;> omega
    let g := fun i => f (reroute b i)
    apply Core.labeling (f:=g)
    refine ⟨?_,?_,G.zero,?_,?_⟩
    · simpa only [Nat.zero_add,Nat.add_zero] using G.bound
    · simpa only [Nat.zero_add,Nat.add_zero] using G.inj
    · intro i hi; change 0<armWeight 0 b g i; unfold armWeight
      rw [same i (by omega)]; exact G.pos i (by omega)
    · intro i j hi hj eq; unfold armWeight at eq
      rw [same i (by omega),same j (by omega)] at eq; exact G.distinct i j (by omega) (by omega) eq
  · exact three_spider_hub_zero a b c (by omega) hab hbc

/-- Arbitrary exterior arm lengths and arbitrary bridge length, when the degree-three
end has a pair admitting a prescribed-zero alpha path. -/
theorem graceful_double_hub_join {n} {T : FinTree n} (a b c m d e : Nat)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c) (ok : d≠2 ∨ e≠2)
    (hT : RealizesPattern T ((junctionPath d e).joinAt
      (((threeArmSpider a b c).addPath m).zeroFirst) (junctionPath d e).root)) :
    IsGraceful T := by
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero d e ok
  obtain ⟨G⟩ := three_spider_hub_zero a b c ha hab hbc
  exact graceful_zero_alpha_join F (G.addPath m).zeroFirst k C rfl hT

theorem graceful_five_arm_join {n} {T : FinTree n} (a b c d e : Nat)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c) (ok : d≠2 ∨ e≠2)
    (hT : RealizesPattern T ((junctionPath d e).joinAt (threeArmSpider a b c)
      (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero d e ok
  obtain ⟨G⟩ := three_spider_hub_zero a b c ha hab hbc
  exact graceful_zero_alpha_join F G k C rfl hT

end GracefulTrees
