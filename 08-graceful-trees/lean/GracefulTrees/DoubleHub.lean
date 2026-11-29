import GracefulTrees.DoubleExtraction
import GracefulTrees.PatternMap
import GracefulTrees.TwoEdgeArms
import GracefulTrees.MixedDoubleHub

namespace GracefulTrees

private theorem fiveCases (j : Fin 5) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +revert

private theorem twoArmMap {n T u} (E : @FinTree.StarEmbedding n T u)
    (empty : ∀ j : Fin 5, j.val<3 → E.length j=0) :
    let A := junctionPath (E.length 3) (E.length 4)
    ∃ M : PatternMap T A, M.vertex A.root=u ∧ ∀ x, M.Covers x ↔ E.Covers x := by
  let d := E.length 3; let e := E.length 4
  let f (i : Fin (d+e+1)) := if i.val≤d then E.vertex 3 (d-i.val) else E.vertex 4 (i.val-d)
  let M : PatternMap T (junctionPath d e) := by
    refine ⟨f,?_,?_⟩
    · intro i j eq; have hi : i.val≤d+e := Nat.le_of_lt_succ i.isLt
      have hj : j.val≤d+e := Nat.le_of_lt_succ j.isLt
      unfold f at eq; split at eq <;> split at eq
      all_goals
        have h := E.inj _ _ _ _ (by dsimp [d,e] at *; omega) (by dsimp [d,e] at *; omega) eq
        apply Fin.ext; simp at h <;> omega
    · intro i; have hi : i.val<d+e := i.isLt
      change T.adj (f i.castSucc) (f i.succ)=true
      simp only [f,Fin.val_castSucc,Fin.val_succ]
      split <;> split
      · rw [T.symm,show d-i.val=d-(i.val+1)+1 by omega]; exact E.step 3 _ (by dsimp [d] at *; omega)
      · have z : i.val=d := by omega
        simp only [z,Nat.sub_self,E.atHub,show d+1-d=1 by omega]
        simpa only [E.atHub] using E.step 4 0 (by dsimp [e] at *; omega)
      · omega
      · rw [show i.val+1-d=i.val-d+1 by omega]; exact E.step 4 _ (by dsimp [e] at *; omega)
  change ∃ M : PatternMap T (junctionPath d e), _
  refine ⟨M,by change f ⟨d,_⟩=u; simp [f,E.atHub],?_⟩
  intro x; constructor
  · rintro ⟨i,h⟩; change f i=x at h; unfold f at h; split at h
    · exact ⟨3,_,by dsimp [d]; omega,h⟩
    · exact ⟨4,_,by have hi : i.val<d+e+1 := i.isLt; dsimp [e] at *; omega,h⟩
  · rintro ⟨j,t,ht,h⟩
    by_cases z : t=0
    · subst t; exact ⟨(junctionPath d e).root,by simpa [M,f,junctionPath,E.atHub] using h⟩
    rcases fiveCases j with rfl | rfl | rfl | rfl | rfl
    · have h0 := empty 0 (by decide); omega
    · have h0 := empty 1 (by decide); omega
    · have h0 := empty 2 (by decide); omega
    · refine ⟨⟨d-t,by change d-t<d+e+1; omega⟩,?_⟩
      change f ⟨d-t,_⟩=x; simpa [f,show d-(d-t)=t by dsimp [d]; omega] using h
    · refine ⟨⟨d+t,by change d+t<d+e+1; dsimp [e]; omega⟩,?_⟩
      change f ⟨d+t,_⟩=x; simpa [f,show ¬d+t≤d by omega] using h

private def armPos (a b i : Nat) : Fin 5 × Nat :=
  if i≤a then (2,i) else if i≤a+b then (3,i-a) else (4,i-(a+b))

private theorem threeArmMap {n T u} (E : @FinTree.StarEmbedding n T u)
    (empty : ∀ j : Fin 5, j.val<2 → E.length j=0) :
    let A := threeArmSpider (E.length 2) (E.length 3) (E.length 4)
    ∃ M : PatternMap T A, M.vertex A.root=u ∧ ∀ x, M.Covers x ↔ E.Covers x := by
  let a := E.length 2; let b := E.length 3; let c := E.length 4
  let pos := armPos a b
  let f (i : Nat) := E.vertex (pos i).1 (pos i).2
  have bound (i : Nat) (hi : i≤a+b+c) : (pos i).2≤E.length (pos i).1 := by
    dsimp [pos,armPos]; (repeat' split) <;> dsimp only [] <;> dsimp [a,b,c] at * <;> omega
  have root : f 0=u := by simp [f,pos,armPos,E.atHub]
  let M : PatternMap T (threeArmSpider a b c) := by
    refine ⟨fun i => f i.val,?_,?_⟩
    · intro i j eq
      have hi : i.val<a+b+c+1 := i.isLt; have hj : j.val<a+b+c+1 := j.isLt
      have h := E.inj _ _ _ _ (bound i (by omega)) (bound j (by omega)) eq
      let decode (j : Fin 5) (t : Nat) := if t=0 then 0 else if j=2 then t else if j=3 then a+t else a+b+t
      have inverse (i) : decode (pos i).1 (pos i).2=i := by
        unfold pos armPos; (repeat' split) <;> simp [decode] <;> (repeat' split) <;> omega
      have x := inverse i.val; have y := inverse j.val
      rcases h with ⟨h,z | k⟩
      · rw [← h,z] at y; rw [z] at x; simp only [decode,ite_true] at x y; exact Fin.ext (by omega)
      · rw [h,k] at x; exact Fin.ext (x.symm.trans y)
    · intro i; have hi : i.val<a+b+c := i.isLt
      have forward (j : Fin 5) (t s : Nat) (step : s=t+1) (h : s≤E.length j) :
          T.adj (E.vertex j t) (E.vertex j s)=true := step ▸ E.step j t (by omega)
      have start (j k : Fin 5) (t s : Nat) (z : t=0) (one : s=1) (h : s≤E.length k) :
          T.adj (E.vertex j t) (E.vertex k s)=true := by
        subst t; subst s; rw [E.atHub]; simpa only [E.atHub] using E.step k 0 h
      have par : ((threeArmSpider a b c).edge i).1.val=(if i.val=a ∨ i.val=a+b then 0 else i.val) := by
        by_cases e : i.val=a ∨ i.val=a+b <;> simp [threeArmSpider,e]
      change T.adj (f _) (f (i.val+1))=true; rw [par]
      dsimp [f,pos,armPos]; (repeat' split) <;> dsimp only [] <;> try omega
      all_goals first
        | apply forward <;> dsimp [a,b,c] at * <;> omega
        | apply start <;> dsimp [a,b,c] at * <;> omega
  refine ⟨M,root,?_⟩
  intro x; constructor
  · rintro ⟨i,h⟩; exact ⟨_,_,bound i (Nat.le_of_lt_succ i.isLt),h⟩
  · rintro ⟨j,t,ht,h⟩
    by_cases z : t=0
    · subst t; exact ⟨0,root.trans ((E.atHub j).symm.trans h)⟩
    rcases fiveCases j with rfl | rfl | rfl | rfl | rfl
    · have h0 := empty 0 (by decide); omega
    · have h0 := empty 1 (by decide); omega
    · refine ⟨⟨t,by change t<a+b+c+1; dsimp [a]; omega⟩,?_⟩
      change f t=x; simpa [f,pos,armPos,show t≤a from ht] using h
    · refine ⟨⟨a+t,by change a+t<a+b+c+1; dsimp [b]; omega⟩,?_⟩
      change f (a+t)=x
      simpa [f,pos,armPos,show ¬a+t≤a by omega,show a+t≤a+b by dsimp [b]; omega] using h
    · refine ⟨⟨a+b+t,by change a+b+t<a+b+c+1; dsimp [c]; omega⟩,?_⟩
      change f (a+b+t)=x
      simpa [f,pos,armPos,show ¬a+b+t≤a by omega,show ¬a+b+t≤a+b by omega] using h

private abbrev smallCore := threeArmSpider 0 2 2

private def checkedTip (P : RootedPattern) (z : Fin (P.size+1)) (f : Fin (P.size+1) → Fin (P.size+1))
    (inj : ∀ a b, f a=f b → a=b) (zero : f z=0)
    (pos : ∀ i, 0<edgeWeight (fun v => (f v).val) (P.edge i))
    (dist : ∀ i j, edgeWeight (fun v => (f v).val) (P.edge i)=edgeWeight (fun v => (f v).val) (P.edge j) → i=j)
    (one : (f P.root).val=1) : TipOne P := ⟨z,⟨f,inj,zero,pos,dist⟩,one⟩

private def twoArmsTip : (k : Nat) → TipOne (smallCore.addPath k)
  | 0 => checkedTip _ 2 (fun i => (#[1,4,0,3,2] : Array (Fin 5))[i.val]!)
      (by dsimp [RootedPattern.addPath,RootedPattern.addLeaf,smallCore,threeArmSpider]; decide) rfl (by decide) (by decide) rfl
  | 1 => checkedTip _ 1 (fun i => (#[4,0,5,2,3,1] : Array (Fin 6))[i.val]!)
      (by dsimp [RootedPattern.addPath,RootedPattern.addLeaf,smallCore,threeArmSpider]; decide) rfl (by decide) (by decide) rfl
  | 2 => checkedTip _ 1 (fun i => (#[6,0,5,2,3,4,1] : Array (Fin 7))[i.val]!)
      (by dsimp [RootedPattern.addPath,RootedPattern.addLeaf,smallCore,threeArmSpider]; decide) rfl (by decide) (by decide) rfl
  | k+3 => (twoArmsTip k).extendThree

private theorem tipBridge {B : RootedPattern} (H : TipOne B) :
    ∃ z, Nonempty (RootedLabeling {twoTwoArms.bridge B 2 B.root with root := z}) := by
  let f (i : Fin 5) := (#[4,0,3,1,2] : Array (Fin 5))[i.val]!
  let L : RootedLabeling twoTwoArms := ⟨f,by decide,rfl,by decide,by decide⟩
  have cut : CrossesCut L 1 := by unfold CrossesCut; decide
  have link : absDiff (3+B.size+1) (1+1+(H.graceful.label B.root).val)=B.size+1 := by
    rw [H.one]; unfold absDiff; split <;> omega
  exact ⟨_,⟨L.bridge H.graceful 1 cut 2 B.root (by
    change absDiff (if 3≤1 then 3 else 3+B.size+1) (1+1+(H.graceful.label B.root).val)=B.size+1
    simpa only [show ¬3≤1 by decide,ite_false] using link)⟩⟩

private structure HubPieces {n} (T : FinTree n) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  m : Nat
  bridgePos : 0<m
  ab : a≤b
  bc : b≤c
  spine : T.Chain m
  core : PatternMap T (threeArmSpider a b c)
  pair : PatternMap T (junctionPath d e)
  base : core.vertex 0=spine.vertex 0
  tip : pair.vertex (junctionPath d e).root=spine.vertex (Fin.last m)
  coreAway : ∀ i, i.val≠0 → ¬core.Covers (spine.vertex i)
  pairAway : ∀ i, i.val≠m → ¬pair.Covers (spine.vertex i)
  disjoint : ∀ x, core.Covers x → ¬pair.Covers x
  full : ∀ x, core.Covers x ∨ pair.Covers x ∨ ∃ i, spine.vertex i=x

private theorem hubCoveredLocal {n T u} (E : @FinTree.StarEmbedding n T u) : E.Covers u :=
  ⟨0,0,Nat.zero_le _,E.atHub 0⟩

private theorem pieces {n} (T : FinTree n) (u v : Fin n) (diff : u≠v)
    (hu : T.deg u≤4) (hv : T.deg v≤3) (other : ∀ x, x≠u → x≠v → T.deg x≤2) :
    ∃ H : HubPieces T, (T.deg u≤3 → H.a=0) ∧ H.spine.vertex 0=u ∧ H.spine.vertex (Fin.last H.m)=v ∧
      (T.deg u≤3 → ∃ J : HubPieces T, J.d=H.b ∧ J.e=H.c) ∧
      (H.d=2 → H.e=2 → (H.a≠2 ∨ H.c≠2) → IsGraceful T) := by
  obtain ⟨q,P,D,hq,hz,hl,full,ord,inside,first,last⟩ :=
    T.double_hub_spine u v diff (by omega) (by omega) other
  let U := D.arms 0; let V := D.arms (Fin.last q)
  have emptyU (j : Fin 5) (h : j.val<2) : U.length j=0 := by
    by_cases z : U.length j=0
    · exact z
    · have b := first j (show 0<U.length j by omega); omega
  have emptyV (j : Fin 5) (h : j.val<3) : V.length j=0 := by
    by_cases z : V.length j=0
    · exact z
    · have b := last j (show 0<V.length j by omega); omega
  obtain ⟨core,base,coversU⟩ := threeArmMap U emptyU
  obtain ⟨pair,tip,coversV⟩ := twoArmMap V emptyV
  let H : HubPieces T := by
    refine ⟨_,_,_,_,_,q,hq,ord 0 2 3 (by decide),ord 0 3 4 (by decide),P,core,pair,base,tip,?_,?_,?_,?_⟩
    · intro i ne h
      have same := D.disjoint 0 i _ ((coversU _).mp h) (show (D.arms i).Covers (P.vertex i) from ⟨0,0,Nat.zero_le _,(D.arms i).atHub 0⟩)
      apply ne; subst i; rfl
    · intro i ne h
      have same := D.disjoint (Fin.last q) i _ ((coversV _).mp h) (show (D.arms i).Covers (P.vertex i) from ⟨0,0,Nat.zero_le _,(D.arms i).atHub 0⟩)
      apply ne; subst i; rfl
    · intro x a b
      have same := D.disjoint 0 (Fin.last q) x ((coversU x).mp a) ((coversV x).mp b)
      have h := congrArg Fin.val same; change 0=q at h; omega
    · intro x; obtain ⟨i,j,t,ht,e⟩ := full x
      by_cases f : i=0
      · subst i; exact Or.inl ((coversU _).mpr ⟨j,t,ht,e⟩)
      by_cases l : i=Fin.last q
      · subst i; exact Or.inr (Or.inl ((coversV _).mpr ⟨j,t,ht,e⟩))
      have fi : i.val≠0 := fun eq => f (Fin.ext eq)
      have la : i.val≠q := fun eq => l (Fin.ext eq)
      have eq := inside i j ⟨by omega,by have h := i.isLt; omega⟩
      have z : t=0 := by omega
      subst t; exact Or.inr (Or.inr ⟨i,((D.arms i).atHub j).symm.trans e⟩)
  have small (deg : T.deg u≤3) : U.length 2=0 := by
    by_cases z : U.length 2=0
    · exact z
    have h := first 2 (show 0<U.length 2 by omega)
    change 5-2+1≤T.deg u at h; omega
  refine ⟨H,small,hz,hl,?_,fun d e reg => graceful_mixed_double_hub D hq full inside emptyU emptyV d e reg⟩
  intro deg
  obtain ⟨lc,lbase,lcov⟩ := threeArmMap V (fun j h => emptyV j (by omega))
  obtain ⟨rp,rtip,rcov⟩ := twoArmMap U (by
    intro j hj; by_cases h : j.val<2
    · exact emptyU j h
    · have z : j=2 := Fin.ext (by change j.val=2; omega)
      subst j; exact small deg)
  let Q : T.Chain q := ⟨fun i => P.vertex i.rev,fun i j e => by
    have h := congrArg Fin.rev (P.inj _ _ e); simpa using h,
    fun i => by rw [T.symm]; simpa [Fin.rev_succ,Fin.rev_castSucc] using P.step i.rev⟩
  let J : HubPieces T := by
    refine ⟨_,_,_,_,_,q,hq,ord _ 2 3 (by decide),ord _ 3 4 (by decide),Q,lc,rp,?_,?_,?_,?_,?_,?_⟩
    · simpa [Q] using lbase
    · simpa [Q] using rtip
    · intro i ne h
      have same := D.disjoint (Fin.last q) i.rev _ ((lcov _).mp h) (hubCoveredLocal _)
      have eq := congrArg Fin.rev same; simp at eq
      exact ne (by rw [← eq]; rfl)
    · intro i ne h
      have same := D.disjoint 0 i.rev _ ((rcov _).mp h) (hubCoveredLocal _)
      have eq := congrArg Fin.rev same; simp at eq
      exact ne (by rw [← eq]; rfl)
    · intro x h k
      exact H.disjoint x ((coversU _).mpr ((rcov _).mp k)) ((coversV _).mpr ((lcov _).mp h))
    · intro x; rcases H.full x with h | h | ⟨i,h⟩
      · exact Or.inr (Or.inl ((rcov _).mpr ((coversU _).mp h)))
      · exact Or.inl ((lcov _).mpr ((coversV _).mp h))
      · exact Or.inr (Or.inr ⟨i.rev,by simpa [Q] using h⟩)
  exact ⟨J,rfl,rfl⟩

private theorem HubPieces.regular {n T} (H : @HubPieces n T) (ok : H.d≠2 ∨ H.e≠2) : IsGraceful T := by
  let A := junctionPath H.d H.e
  let B := (threeArmSpider H.a H.b H.c).addPath H.m
  obtain ⟨N,endpt,cov⟩ := H.core.along H.spine H.base (fun i hi => H.coreAway i (by omega)) H.m (by omega)
  let W : PatternMap T B.zeroFirst := N.zeroFirst
  have z : W.vertex 0 = H.spine.vertex (Fin.last H.m) := by
    change N.vertex (swapRoot B 0)=_
    have eq : swapRoot B 0=B.root := by by_cases h : (0 : Fin (B.size+1))=B.root <;> simp [swapRoot,h]
    rw [eq]; exact endpt
  have image (x) : W.Covers x ↔ N.Covers x := by
    constructor
    · rintro ⟨j,h⟩; exact ⟨swapRoot B j,h⟩
    · rintro ⟨j,h⟩; exact ⟨swapRoot B j,by change N.vertex (swapRoot B (swapRoot B j))=x; rwa [swapTwice]⟩
  have common (i j) (eq : H.pair.vertex i=W.vertex j) : j=0 := by
    have l : H.pair.Covers (W.vertex j) := ⟨i,eq⟩
    rcases (cov _).mp ((image _).mp ⟨j,rfl⟩) with core | ⟨k,_,hit⟩
    · exact False.elim (H.disjoint _ core l)
    · have e : k=Fin.last H.m := by
        by_cases last : k.val=H.m
        · exact Fin.ext last
        · exact False.elim (H.pairAway k last (hit ▸ l))
      subst k; exact W.inj _ _ (hit.symm.trans z.symm)
  obtain ⟨J,joined⟩ := H.pair.join W A.root (H.tip.trans z.symm) common
  have full x : J.Covers x := by
    apply (joined x).mpr
    rcases H.full x with h | h | ⟨i,h⟩
    · exact Or.inr ((image _).mpr ((cov _).mpr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr ((image _).mpr ((cov _).mpr (Or.inr ⟨i,Nat.le_of_lt_succ i.isLt,h⟩)))
  obtain ⟨F,k,cross,_⟩ := alpha_path_prescribed_zero H.d H.e ok
  obtain ⟨G⟩ := three_arm_hub_zero_with_empty H.a H.b H.c H.ab H.bc
  obtain ⟨r,⟨L⟩⟩ := zero_alpha_join_labeling F (G.addPath H.m).zeroFirst k cross rfl
  exact graceful_of_realizesPattern L (J.realizes full L)

private theorem HubPieces.twoEnd {n T} (H : @HubPieces n T) (hd : H.d=2) (he : H.e=2)
    (tipOne : TipOne ((threeArmSpider H.a H.b H.c).addPath (H.m-1))) : IsGraceful T := by
  let k := H.m-1
  let B := (threeArmSpider H.a H.b H.c).addPath k
  obtain ⟨N,endpt,cov⟩ := H.core.along H.spine H.base (fun i hi => H.coreAway i (by omega)) k (by dsimp [k]; omega)
  -- The junction and the outer alpha witness use the same five-vertex path in linear order.
  have getPair (d e : Nat) (D : d=2) (E : e=2) (P : PatternMap T (junctionPath d e)) :
      ∃ Q : PatternMap T twoTwoArms, Q.vertex 2=P.vertex (junctionPath d e).root ∧
        ∀ x, Q.Covers x ↔ P.Covers x := by
    subst d; subst e
    exact ⟨⟨P.vertex,P.inj,P.step⟩,rfl,fun _ => Iff.rfl⟩
  obtain ⟨R,center,part⟩ := getPair H.d H.e hd he H.pair
  have hm := H.bridgePos
  let i : Fin H.m := ⟨k,by dsimp [k]; omega⟩
  have last : i.succ=Fin.last H.m := Fin.ext (by dsimp [i,k]; omega)
  have edge := H.spine.step i
  rw [last,T.symm] at edge
  have link : T.adj (R.vertex 2) (N.vertex B.root)=true := by
    rw [center,H.tip,endpt]; exact edge
  have sep (r j) (eq : R.vertex r=N.vertex j) : False := by
    have l := (part _).mp (show R.Covers (N.vertex j) from ⟨r,eq⟩)
    rcases (cov _).mp ⟨j,rfl⟩ with core | ⟨s,b,hit⟩
    · exact H.disjoint _ core l
    · exact H.pairAway s (by dsimp [k] at b; omega) (hit ▸ l)
  obtain ⟨J,joined⟩ := R.bridge N 2 B.root link sep
  have full x : J.Covers x := by
    apply (joined x).mpr
    rcases H.full x with h | h | ⟨j,h⟩
    · exact Or.inr ((cov _).mpr (Or.inl h))
    · exact Or.inl ((part _).mpr h)
    · by_cases before : j.val≤k
      · exact Or.inr ((cov _).mpr (Or.inr ⟨j,before,h⟩))
      · have last : j=Fin.last H.m := Fin.ext (by change j.val=H.m; have z := j.isLt; dsimp [k] at before; omega)
        subst j; exact Or.inl ⟨2,center.trans (H.tip.trans h)⟩
  obtain ⟨r,⟨L⟩⟩ := tipBridge tipOne
  exact graceful_of_realizesPattern L (J.realizes full L)



/-- Two branch vertices of degree three, with arbitrary positive arms and separation. -/
theorem graceful_two_degree_three_hubs {n} (T : FinTree n) (u v : Fin n) (diff : u≠v)
    (hu : T.deg u≤3) (hv : T.deg v≤3) (others : ∀ x, x≠u → x≠v → T.deg x≤2) : IsGraceful T := by
  obtain ⟨H,zero,_,_,swap,_⟩ := pieces T u v diff (by omega) hv others
  by_cases regular : H.d≠2 ∨ H.e≠2
  · exact H.regular regular
  by_cases other : H.b≠2 ∨ H.c≠2
  · obtain ⟨J,b,c⟩ := swap hu
    exact J.regular (by omega)
  apply H.twoEnd (by omega) (by omega)
  rw [zero hu,show H.b=2 by omega,show H.c=2 by omega]
  exact twoArmsTip _

/-- Every nonempty numbered tree with at most four leaves admits a graceful labeling. -/
theorem four_leaf_trees (n : Nat) (hn : 1≤n) (T : FinTree n) (leaves : T.leafCount≤4) :
    IsGraceful T := by
  by_cases sp : T.IsSpider
  · exact five_leg_spiders n hn T sp (by omega)
  let bs := (List.finRange n).filter (fun v => decide (3≤T.deg v))
  have many : 1<bs.length := Nat.lt_of_not_ge sp
  have bound := List.length_filter_le (fun v => decide (3≤T.deg v)) (List.finRange n)
  change bs.length≤(List.finRange n).length at bound; simp at bound
  have h := T.leaves_eq_excess (by omega)
  change T.leafCount=2+((bs.map T.deg).map (fun d => d-2)).sum at h
  have big (v) : v∈bs ↔ 3≤T.deg v := by simp [bs]
  have nd : bs.Nodup := (List.nodup_finRange _).filter _
  cases eq : bs with
  | nil => simp [eq] at many
  | cons u xs =>
    cases xs with
    | nil => simp [eq] at many
    | cons v ys =>
      have bu := (big u).mp (by simp [eq])
      have bv := (big v).mp (by simp [eq])
      cases ys with
      | cons w ws =>
        have bw := (big w).mp (by simp [eq])
        simp [eq] at h; omega
      | nil =>
        have diff : u≠v := by simpa [eq] using nd
        simp [eq] at h
        apply graceful_two_degree_three_hubs T u v diff (by omega) (by omega)
        intro w a b
        have t := big w; simp [eq,a,b] at t; omega


theorem graceful_degree_four_three_hubs {n} (T : FinTree n) (u v : Fin n) (diff : u≠v)
    (hu : T.deg u≤4) (hv : T.deg v≤3) (others : ∀ x, x≠u → x≠v → T.deg x≤2) : IsGraceful T := by
  obtain ⟨H,_,_,_,_,mixed⟩ := pieces T u v diff hu hv others
  by_cases reg : H.d≠2 ∨ H.e≠2
  · exact H.regular reg
  by_cases left : H.a≠2 ∨ H.c≠2
  · exact mixed (by omega) (by omega) left
  have a : H.a=2 := by omega
  have c : H.c=2 := by omega
  have b : H.b=2 := by have := H.ab; have := H.bc; omega
  apply H.twoEnd (by omega) (by omega)
  rw [a,b,c]; exact three_two_arms_tip_one _

/-- Every degree-four/degree-three five-leaf tree, in either vertex-number order. -/
theorem double_hub_five_leaf_trees {n} (T : FinTree n)
    (degrees : T.branchDegrees=[4,3] ∨ T.branchDegrees=[3,4]) : IsGraceful T := by
  let bs := (List.finRange n).filter (fun v => decide (3≤T.deg v))
  change bs.map T.deg=[4,3] ∨ bs.map T.deg=[3,4] at degrees
  have big (v) : v∈bs ↔ 3≤T.deg v := by simp [bs]
  have nd : bs.Nodup := (List.nodup_finRange _).filter _
  cases e : bs with
  | nil => simp [e] at degrees
  | cons u xs =>
    cases xs with
    | nil => simp [e] at degrees
    | cons v ys =>
      cases ys with
      | cons w ws => simp [e] at degrees
      | nil =>
        have diff : u≠v := by simpa [e] using nd
        have other (x) (a : x≠u) (b : x≠v) : T.deg x≤2 := by
          have h := big x; simp [e,a,b] at h; omega
        simp [e] at degrees
        rcases degrees with h | h
        · exact graceful_degree_four_three_hubs T u v diff (by omega) (by omega) other
        · exact graceful_degree_four_three_hubs T v u (Ne.symm diff) (by omega) (by omega)
            (fun x a b => other x b a)

end GracefulTrees
