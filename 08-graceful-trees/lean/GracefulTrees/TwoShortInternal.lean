import GracefulTrees.PathArithmetic

namespace GracefulTrees.TwoShortInternal
open PathArithmetic

/-- Number from the long tip towards its hub, then along the two short arms. -/
def parent (k i : Nat) := if i=k+2 then k else i
def wt (k : Nat) (f : Seq) (i : Nat) := absDiff (f (parent k i)) (f (i+1))
def cutAt (k : Nat) (f : Seq) (t : Nat) := ∀ i, i<k+4 → Cross t (f (parent k i)) (f (i+1))

structure Valid (k : Nat) (f : Seq) : Prop where
  bound : ∀ i, i<k+5 → f i<k+5
  inj : ∀ i j, i<k+5 → j<k+5 → f i=f j → i=j
  pos : ∀ i, i<k+4 → 0<wt k f i
  distinct : ∀ i j, i<k+4 → j<k+4 → wt k f i=wt k f j → i=j

theorem wtBound {k f} (F : Valid k f) {i} (hi : i<k+4) : wt k f i<k+5 := by
  have p := F.bound (parent k i) (by unfold parent; split <;> omega)
  have t := F.bound (i+1) (by omega)
  unfold wt absDiff; split <;> omega

private theorem pathBound {n f} (F : Good n f) {i} (hi : i+1<n) :
    0<weight f i ∧ weight f i<n := by
  have := F.bound i (by omega); have := F.bound _ hi
  have ne : f i≠f (i+1) := fun h => by have := F.inj _ _ (by omega) hi h; omega
  unfold weight absDiff; split <;> omega

private theorem liftInj {t n x y} (h : lift t n x=lift t n y) : x=y := by
  unfold lift at h; split at h <;> split at h <;> omega

private theorem liftWeight {t n x y} (h : Cross t x y) :
    absDiff (lift t n x) (lift t n y)=n+absDiff x y := by
  unfold Cross at h; unfold absDiff lift; (repeat' split) <;> omega

private theorem shiftWeight (s x y : Nat) : absDiff (s+x) (s+y)=absDiff x y := by
  unfold absDiff; split <;> split <;> omega

def concat (p : Nat) (x y : Seq) (i : Nat) := if i<p then x i else y (i-p)

private theorem leftWeight {p k i x y} (hi : i+1<p) :
    wt (p+k) (concat p x y) i=weight x i := by
  simp [wt,parent,concat,weight,show i≠p+k+2 by omega,show i<p by omega,hi]

private theorem midWeight {p k x y} (hp : 0<p) :
    wt (p+k) (concat p x y) (p-1)=absDiff (x (p-1)) (y 0) := by
  simp [wt,parent,concat,show p-1≠p+k+2 by omega,show p-1<p by omega,show p-1+1=p by omega]

private theorem rightWeight {p k i x y} (hi : p≤i) :
    wt (p+k) (concat p x y) i=wt k y (i-p) := by
  have a : p≤parent (p+k) i := by unfold parent; split <;> omega
  have b : parent (p+k) i-p=parent k (i-p) := by unfold parent; (repeat' split) <;> omega
  simp only [wt,concat,ite_eq_right (show ¬parent (p+k) i<p by omega),b,
    ite_eq_right (show ¬i+1<p by omega),show i+1-p=i-p+1 by omega]

/-- Glue the endpoint of a path to the tip of a shorter two-short-arm spider by one edge.
Each component occupies one consecutive interval of weights. -/

private theorem concatValid {p k dp dt gap : Nat} {x y f g : Seq}
    (F : Good p f) (G : Valid k g) (hp : 0<p)
    (xb : ∀ i, i<p → x i<p+k+5) (yb : ∀ i, i<k+5 → y i<p+k+5)
    (xi : ∀ i j, i<p → j<p → x i=x j → f i=f j)
    (yi : ∀ i j, i<k+5 → j<k+5 → y i=y j → g i=g j)
    (sep : ∀ i j, i<p → j<k+5 → x i≠y j)
    (xw : ∀ i, i+1<p → weight x i=dp+weight f i)
    (yw : ∀ i, i<k+4 → wt k y i=dt+wt k g i)
    (link : absDiff (x (p-1)) (y 0)=gap)
    (ranges : (gap=p ∧ dp=0 ∧ dt=p) ∨ (gap=k+5 ∧ dp=k+5 ∧ dt=0)) :
    Valid (p+k) (concat p x y) := by
  let h := concat p x y
  have info (i : Nat) (hi : i<p+k+4) :
      (i+1<p ∧ wt (p+k) h i=dp+weight f i ∧ 0<weight f i ∧ weight f i<p) ∨
      (i=p-1 ∧ wt (p+k) h i=gap) ∨
      (p≤i ∧ wt (p+k) h i=dt+wt k g (i-p) ∧ 0<wt k g (i-p) ∧ wt k g (i-p)<k+5) := by
    by_cases a : i+1<p
    · exact Or.inl ⟨a,(leftWeight a).trans (xw _ a),pathBound F a⟩
    by_cases b : p≤i
    · have small : i-p<k+4 := by omega
      exact Or.inr (Or.inr ⟨b,(rightWeight b).trans (yw _ small),G.pos _ small,wtBound G small⟩)
    have e : i=p-1 := by omega
    exact Or.inr (Or.inl ⟨e,e ▸ (midWeight hp).trans link⟩)
  constructor
  · intro i hi; unfold concat; split
    · exact xb _ (by omega)
    · exact yb _ (by omega)
  · intro i j hi hj eq
    unfold concat at eq; split at eq <;> split at eq
    · exact F.inj i j (by omega) (by omega) (xi _ _ (by omega) (by omega) eq)
    · exact False.elim (sep _ _ (by omega) (by omega) eq)
    · exact False.elim (sep _ _ (by omega) (by omega) eq.symm)
    · have z := G.inj _ _ (by omega) (by omega) (yi _ _ (by omega) (by omega) eq); omega
  · intro i hi; change 0<wt (p+k) h i; have := info i hi; omega
  · intro i j hi hj eq; change wt (p+k) h i=wt (p+k) h j at eq
    rcases info i hi with ⟨a,b,d,t⟩ | ⟨a,b⟩ | ⟨a,b,d,t⟩ <;>
      rcases info j hj with ⟨e,l,w,s⟩ | ⟨e,l⟩ | ⟨e,l,w,s⟩ <;> try omega
    · exact F.distinct _ _ a e (by omega)
    · have z := G.distinct (i-p) (j-p) (by omega) (by omega) (by omega); omega

def initialBlock (p k t : Nat) (f g : Seq) :=
  concat p (fun i => lift t (k+5) (f i)) (fun j => t+1+g j)

theorem prefixValid {p k t f g} (F : Good p f) (C : Alpha p f t) (G : Valid k g)
    (ht : t<p) (link : Link p (k+5) t f g) : Valid (p+k) (initialBlock p k t f g) := by
  apply concatValid (dp:=k+5) (dt:=0) (gap:=k+5) F G (by omega)
  · intro i hi; have := F.bound _ hi; unfold lift; split <;> omega
  · intro i hi; have := G.bound _ hi; omega
  · intro i j _ _ h; exact liftInj h
  · intro i j _ _ h; omega
  · intro i j _ hj h; have := G.bound _ hj; unfold lift at h; split at h <;> omega
  · intro i hi; exact liftWeight (C i hi)
  · intro i _; simp only [wt,Nat.zero_add]; exact shiftWeight _ _ _
  · exact link
  · exact Or.inr ⟨rfl,rfl,rfl⟩

theorem prefixAlpha {p k t b f g} (C : Alpha p f t) (B : cutAt k g b) (hb : b<k+5)
    (opp : (f (p-1)≤t ∧ b<g 0) ∨ (t<f (p-1) ∧ g 0≤b)) :
    cutAt (p+k) (initialBlock p k t f g) (t+1+b) := by
  intro i hi
  by_cases l : i+1<p
  · have h := C i l; unfold Cross at *
    simp only [initialBlock,concat,parent,ite_eq_right (show i≠p+k+2 by omega),
      ite_eq_left (show i<p by omega),ite_eq_left l,lift]
    rcases h with h | h <;> (repeat' split) <;> omega
  by_cases r : p≤i
  · have h := B (i-p) (by omega); unfold Cross at *
    have bnd : p≤parent (p+k) i := by unfold parent; split <;> omega
    have eq : parent (p+k) i-p=parent k (i-p) := by unfold parent; (repeat' split) <;> omega
    simp only [initialBlock,concat,ite_eq_right (show ¬parent (p+k) i<p by omega),
      ite_eq_right (show ¬i+1<p by omega),eq,show i+1-p=i-p+1 by omega]; omega
  have e : i=p-1 := by omega
  rw [← e] at opp; unfold Cross
  simp only [initialBlock,concat,parent,ite_eq_right (show i≠p+k+2 by omega),
    ite_eq_left (show i<p by omega),ite_eq_right l,show i+1-p=0 by omega,lift]
  split <;> omega

def extendTip (p t : Nat) (g f : Seq) :=
  concat p (fun i => t+1+rev p g i) (fun j => lift t p (f j))

theorem extendValid {p k t f g} (F : Valid k f) (C : cutAt k f t) (G : Good p g)
    (hp : 0<p) (ht : t<k+5)
    (link : absDiff (t+1+g 0) (lift t p (f 0))=p) : Valid (p+k) (extendTip p t g f) := by
  have R := revGood G
  apply concatValid (dp:=0) (dt:=p) (gap:=p) R F hp
  · intro i hi; have := R.bound i hi; omega
  · intro j hj; have := F.bound j hj; unfold lift; split <;> omega
  · intro i j _ _ h; omega
  · intro i j _ _ h; exact liftInj h
  · intro i j hi _ h; have := R.bound i hi; unfold lift at h; split at h <;> omega
  · intro i _; simp only [weight,Nat.zero_add]; exact shiftWeight _ _ _
  · intro i hi; exact liftWeight (C i hi)
  · simpa [rev] using link
  · exact Or.inl ⟨rfl,rfl,rfl⟩

theorem complementValid {k f} (F : Valid k f) : Valid k (comp (k+5) f) := by
  have w (i : Nat) (hi : i<k+4) : wt k (comp (k+5) f) i=wt k f i := by
    have := F.bound (parent k i) (by unfold parent; split <;> omega); have := F.bound (i+1) (by omega)
    unfold wt comp absDiff; split <;> split <;> omega
  constructor
  · intro i _; unfold comp; omega
  · intro i j hi hj h; have := F.bound _ hi; have := F.bound _ hj
    apply F.inj i j hi hj; unfold comp at h; omega
  · intro i hi; rw [w _ hi]; exact F.pos i hi
  · intro i j hi hj eq; rw [w _ hi,w _ hj] at eq; exact F.distinct i j hi hj eq

def Checked (k : Nat) (f : Seq) : Prop :=
  (∀ i : Fin (k+5), f i<k+5) ∧ (∀ i j : Fin (k+5), f i=f j → i=j) ∧
  (∀ i : Fin (k+4), 0<wt k f i) ∧ (∀ i j : Fin (k+4), wt k f i=wt k f j → i=j)

instance (k f) : Decidable (Checked k f) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem validOf {k f} (h : Checked k f) : Valid k f :=
  ⟨fun i hi => h.1 ⟨i,hi⟩,fun i j hi hj eq => congrArg Fin.val (h.2.1 ⟨i,hi⟩ ⟨j,hj⟩ eq),
    fun i hi => h.2.2.1 ⟨i,hi⟩,fun i j hi hj eq => congrArg Fin.val (h.2.2.2 ⟨i,hi⟩ ⟨j,hj⟩ eq)⟩

def AlphaChecked (k : Nat) (f : Seq) (b : Nat) :=
  ∀ i : Fin (k+4), (f (parent k i)≤b ∧ b<f (i.val+1)) ∨ (f (i.val+1)≤b ∧ b<f (parent k i))
instance (k f b) : Decidable (AlphaChecked k f b) := inferInstanceAs (Decidable (∀ _, _ ∨ _))
theorem cutOf {k f b} (h : AlphaChecked k f b) : cutAt k f b :=
  fun i hi => h ⟨i,hi⟩

private def row (xs : List Nat) (i : Nat) := xs[i]?.getD 0
def One (k : Nat) := ∃ f, Valid k f ∧ cutAt k f ((k+4)/2) ∧ f 0=1
private theorem oneSeed (k : Nat) (lo : 3≤k) (hi : k≤6) : One k := by
  have cases : k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨row [1,7,0,5,2,6,3,4],validOf (by decide),cutOf (by decide),rfl⟩
  · exact ⟨row [1,7,0,8,3,6,2,5,4],validOf (by decide),cutOf (by decide),rfl⟩
  · exact ⟨row [1,5,4,6,3,9,0,8,2,7],validOf (by decide),cutOf (by decide),rfl⟩
  · exact ⟨row [1,8,2,10,0,9,4,7,3,6,5],validOf (by decide),cutOf (by decide),rfl⟩

theorem one (k : Nat) (hk : 3≤k) : One k := by
  by_cases seed : k≤6
  · exact oneSeed k hk seed
  let j := k-4
  obtain ⟨g,G,B,h⟩ := one j (by dsimp [j]; omega)
  let f := inv 4 1 (zig 4)
  have F : Good 4 f := by
    change Good 4 (inv 4 1 (zig 4))
    exact invGood (zigGood 4) (zigAlpha 4) (by decide)
  have C : Alpha 4 f 1 := by
    intro i hi
    have h : ∀ i : Fin 3, (f i≤1 ∧ 1<f (i.val+1)) ∨ (f (i.val+1)≤1 ∧ 1<f i) := by decide
    exact h ⟨i,by omega⟩
  have eq : k=4+j := by dsimp [j]; omega
  rw [eq]
  refine ⟨initialBlock 4 j 1 f g,prefixValid F C G (by decide) ?_,?_,?_⟩
  · change absDiff (lift 1 (j+5) 3) (1+1+g 0)=j+5
    rw [h]; simp [lift,absDiff]
  · rw [show (4+j+4)/2=1+1+(j+4)/2 by omega]
    apply prefixAlpha C B (by omega)
    right; exact ⟨by decide,by rw [h]; omega⟩
  · change lift 1 (j+5) 1=1; rfl
termination_by k
decreasing_by simp_wf; omega

private theorem tipZero (k : Nat) : ∃ f, Valid k f ∧ f 0=0 := by
  induction k with
  | zero => exact ⟨row [0,4,1,2,3],validOf (by decide),rfl⟩
  | succ k ih =>
    obtain ⟨f,F,z⟩ := ih
    rw [show k+1=1+k by omega]
    refine ⟨initialBlock 1 k 0 (zig 1) (comp (k+5) f),
      prefixValid (zigGood 1) (zigAlpha 1) (complementValid F) (by decide) ?_,rfl⟩
    simp [Link,zig,lift,comp,z,absDiff]; omega

private theorem tipOne (k : Nat) : ∃ f, Valid k f ∧ f 0=1 := by
  by_cases big : 3≤k
  · obtain ⟨f,F,_,h⟩ := one k big; exact ⟨f,F,h⟩
  have cases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨row [1,4,0,3,2],validOf (by decide),rfl⟩
  · exact ⟨row [1,4,0,5,2,3],validOf (by decide),rfl⟩
  · exact ⟨row [1,4,6,0,5,2,3],validOf (by decide),rfl⟩


def Prescribed (k r : Nat) := ∃ f, Valid k f ∧ f 0=r

private theorem tipPrefix {p k r} (hp : 0<p) (hr : r≤(p-1)/2) (ok : r=0 ∨ p≠4*r+1)
    (base : Prescribed k r) : Prescribed (p+k) r := by
  obtain ⟨f,F,C,h,last⟩ := alphaStartEnds p r hp hr ok
  obtain ⟨g,G,z⟩ := base
  have bound := G.bound 0 (by omega)
  by_cases odd : p%2=1
  · refine ⟨initialBlock p k ((p-1)/2) f (comp (k+5) g),
      prefixValid F C (complementValid G) (by omega) ?_,?_⟩
    · simp only [Link,last,lastLabel,odd,ite_true,lift,comp,z,absDiff]
      (repeat' split) <;> omega
    · simp [initialBlock,concat,h,lift,hp,hr]
  · refine ⟨initialBlock p k ((p-1)/2) f g,prefixValid F C G (by omega) ?_,?_⟩
    · simp only [Link,last,lastLabel,odd,ite_false,lift,z,absDiff]
      (repeat' split) <;> omega
    · simp [initialBlock,concat,h,lift,hp,hr]

private theorem maxTip (k : Nat) : Prescribed k (k+4) := by
  obtain ⟨f,F,h⟩ := tipZero k
  exact ⟨comp _ f,complementValid F,by simp [comp,h]⟩

private theorem nextTip (k : Nat) : Prescribed k (k+3) := by
  obtain ⟨f,F,h⟩ := tipOne k
  exact ⟨comp _ f,complementValid F,by simp [comp,h]⟩

private theorem smallBase (k r : Nat) (hk : k=1 ∨ k=2) (hr : r=2 ∨ r=3) : Prescribed k r := by
  rcases hk with rfl | rfl <;> rcases hr with rfl | rfl
  · exact ⟨row [2,0,5,1,3,4],validOf (by decide),rfl⟩
  · exact ⟨row [3,5,0,4,2,1],validOf (by decide),rfl⟩
  · exact ⟨row [2,3,0,6,4,5,1],validOf (by decide),rfl⟩
  · exact ⟨row [3,4,0,6,1,2,5],validOf (by decide),rfl⟩

theorem smallTip {k r : Nat} (hk : 12≤k) (hr : 3*r+2≤k+5) : Prescribed k r := by
  by_cases z : r=0
  · subst r; exact tipZero k
  by_cases o : r=1
  · subst r; exact tipOne k
  by_cases small : r≤3
  · let j := if k-1=4*r+1 then 2 else 1
    have hj : j=1 ∨ j=2 := by dsimp [j]; split <;> omega
    have ok : k-j≠4*r+1 := by dsimp [j]; split <;> omega
    have eq : k=(k-j)+j := by omega
    exact eq ▸ tipPrefix (p:=k-j) (by omega) (by omega) (Or.inr ok) (smallBase j r hj (by omega))
  let j := if k-(r-4)=4*r+1 then r-3 else r-4
  have base : Prescribed j r := by
    dsimp [j]; split
    · simpa [show r-3+3=r by omega] using nextTip (r-3)
    · simpa [show r-4+4=r by omega] using maxTip (r-4)
  have jac : j=r-3 ∨ j=r-4 := by dsimp [j]; split <;> omega
  have ok : k-j≠4*r+1 := by dsimp [j]; split <;> omega
  have eq : k=(k-j)+j := by omega
  exact eq ▸ tipPrefix (p:=k-j) (by omega) (by dsimp [j]; split <;> omega) (Or.inr ok) base

def Internal (m c : Nat) := ∃ f, Valid (c+m) f ∧ f c=0

private theorem extendMiddle {m c s t : Nat} {f : Seq} (F : Valid (s+m) f) (C : cutAt (s+m) f t)
    (ht : t<s+m+5) (hz : f s=0) (p : Nat) (hp : 0<p) (eq : c=p+s)
    (r : Nat) (hr : r<p) (link : absDiff (t+1+r) (lift t p (f 0))=p) : Internal m c := by
  obtain ⟨g,G,h⟩ := ordinaryStart p r hr
  have V := extendValid F C G hp ht (by rw [h]; exact link)
  refine ⟨extendTip p t g f,?_,?_⟩
  · rw [show c+m=p+(s+m) by omega]; exact V
  · simp [extendTip,concat,show ¬c<p by omega,show c-p=s by omega,hz,lift]

private theorem largeMiddle (m c : Nat) (hm : 5≤m) (hc : 0<c) (small : c≠1 → 4*(c/2)≤m+5 →
    Internal m c) : Internal m c := by
  let k := m-2
  obtain ⟨g,G,B,tip⟩ := one k (by dsimp [k]; omega)
  let path := row [1,0,2]
  have F : Good 3 path := by
    constructor
    · intro i hi; have H : ∀ i : Fin 3, path i<3 := by decide
      exact H ⟨i,hi⟩
    · intro i j hi hj e; have H : ∀ i j : Fin 3, path i=path j → i=j := by decide
      exact congrArg Fin.val (H ⟨i,hi⟩ ⟨j,hj⟩ e)
    · intro i j hi hj e; have H : ∀ i j : Fin 2, weight path i=weight path j → i=j := by decide
      exact congrArg Fin.val (H ⟨i,by omega⟩ ⟨j,by omega⟩ e)
  have C : Alpha 3 path 0 := by
    intro i hi; have h : ∀ i : Fin 2, (path i≤0 ∧ 0<path (i.val+1)) ∨
          (path (i.val+1)≤0 ∧ 0<path i) := by decide
    exact h ⟨i,by omega⟩
  let f := initialBlock 3 k 0 path g
  have eq : 1+m=3+k := by dsimp [k]; omega
  have V : Valid (1+m) f := by
    rw [eq]; apply prefixValid F C G (by decide)
    change absDiff (lift 0 (k+5) 2) (0+1+g 0)=k+5; rw [tip]; simp [lift,absDiff] <;> omega
  let b := 1+(k+4)/2
  have Cut : cutAt (1+m) f b := by
    rw [eq]; apply prefixAlpha C B (by omega); right; exact ⟨by decide,by rw [tip]; omega⟩
  have zero : f 1=0 := rfl
  have endVal : f 0=k+6 := by change 1+(k+5)=k+6; omega
  by_cases oneEdge : c=1
  · subst c; exact ⟨f,V,zero⟩
  by_cases short : c-1≤k+5-b
  · exact small oneEdge (by dsimp [b,k] at short; omega)
  apply extendMiddle V Cut (by dsimp [b,k]; omega) zero (c-1) (by omega) (by omega)
    (k+5-b) (by omega)
  rw [endVal]; unfold lift absDiff; dsimp [b,k] at *; (repeat' split) <;> omega

private theorem shortMiddle {m c} (hm : 13≤m) (hr : 4*(c/2)≤m+5) : Internal m c := by
  let k := m-1; let t := c/2
  obtain ⟨f,F,h⟩ := smallTip (k:=k) (r:=t) (by dsimp [k]; omega) (by dsimp [k,t]; omega)
  let g := rev (c+1) (zig (c+1))
  have G := revGood (zigGood (c+1))
  have C : Alpha (c+1) g t := by simpa [g,t] using revAlpha (zigAlpha (c+1))
  have zero : g c=0 := by simp [g,rev,zig]
  have V := prefixValid G C (complementValid F) (by dsimp [t]; omega) (by
    change absDiff (lift t (k+5) (g (c+1-1))) (t+1+comp (k+5) f 0)=k+5
    have b := F.bound 0 (by omega); simp [zero,lift,comp,h,absDiff]; omega)
  refine ⟨initialBlock (c+1) k t g (comp (k+5) f),?_,?_⟩
  · rw [show c+m=c+1+k by dsimp [k]; omega]; exact V
  · simp [initialBlock,concat,zero,lift]

private theorem smallLong {m c} (hm : 1≤m ∧ m≤4) (hc : 11≤c) : Internal m c := by
  have cases : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · let f := row [1,7,0,5,2,6,3,4]
    apply extendMiddle (s:=2) (f:=f) (t:=3) (validOf (by decide)) (cutOf (by decide)) (by decide) rfl
      (c-2) (by omega) (by omega) (c-5) (by omega)
    change absDiff (3+1+(c-5)) (lift 3 (c-2) 1)=c-2; simp [lift,absDiff] <;> (repeat' split) <;> omega
  · let f := row [6,0,7,2,5,1,4,3]
    apply extendMiddle (s:=1) (f:=f) (t:=3) (validOf (by decide)) (cutOf (by decide)) (by decide) rfl
      (c-1) (by omega) (by omega) 2 (by omega)
    change absDiff (3+1+2) (lift 3 (c-1) 6)=c-1; simp [lift,absDiff] <;> (repeat' split) <;> omega
  · let f := row [6,0,8,1,5,2,7,3,4]
    apply extendMiddle (s:=1) (f:=f) (t:=3) (validOf (by decide)) (cutOf (by decide)) (by decide) rfl
      (c-1) (by omega) (by omega) 2 (by omega)
    change absDiff (3+1+2) (lift 3 (c-1) 6)=c-1; simp [lift,absDiff] <;> (repeat' split) <;> omega
  · let f := row [6,0,9,1,8,4,7,2,5,3]
    apply extendMiddle (s:=1) (f:=f) (t:=4) (validOf (by decide)) (cutOf (by decide)) (by decide) rfl
      (c-1) (by omega) (by omega) 1 (by omega)
    change absDiff (4+1+1) (lift 4 (c-1) 6)=c-1; simp [lift,absDiff] <;> (repeat' split) <;> omega

private def finiteRow : Nat → Nat → Seq
  | 1, 1 => row [6,0,5,1,4,3,2]
  | 1, 2 => row [1,7,0,5,2,6,3,4]
  | 1, 3 => row [7,1,8,0,5,2,6,3,4]
  | 1, 4 => row [2,7,5,4,0,9,1,8,3,6]
  | 1, 5 => row [5,6,4,1,10,0,8,2,9,3,7]
  | 1, 6 => row [7,4,6,5,1,11,0,9,2,10,3,8]
  | 1, 7 => row [4,8,5,7,6,1,12,0,10,2,11,3,9]
  | 1, 8 => row [4,9,5,8,6,7,1,13,0,11,2,12,3,10]
  | 1, 9 => row [9,4,10,6,7,5,8,1,14,0,12,2,13,3,11]
  | 1, 10 => row [5,10,4,11,7,8,6,9,1,15,0,13,2,14,3,12]
  | 2, 1 => row [6,0,7,2,5,1,4,3]
  | 2, 2 => row [1,8,0,6,2,7,4,3,5]
  | 2, 3 => row [8,1,9,0,6,2,7,4,3,5]
  | 2, 4 => row [5,4,6,9,0,10,2,8,1,7,3]
  | 2, 5 => row [4,7,5,6,10,0,11,2,9,1,8,3]
  | 2, 6 => row [4,8,5,7,6,11,0,12,2,10,1,9,3]
  | 2, 7 => row [9,4,8,5,7,6,12,0,13,2,11,1,10,3]
  | 2, 8 => row [5,10,4,8,7,9,6,13,0,14,2,12,1,11,3]
  | 2, 9 => row [10,5,11,4,8,7,9,6,14,0,15,2,13,1,12,3]
  | 2, 10 => row [10,7,9,8,4,12,5,11,6,15,0,16,2,14,1,13,3]
  | 3, 1 => row [6,0,8,1,5,2,7,3,4]
  | 3, 2 => row [1,9,0,7,5,8,2,6,3,4]
  | 3, 3 => row [9,1,10,0,7,5,8,2,6,3,4]
  | 3, 4 => row [5,4,6,9,0,11,1,8,2,10,3,7]
  | 3, 5 => row [4,7,5,6,10,0,12,1,9,2,11,3,8]
  | 3, 6 => row [4,8,5,7,6,11,0,13,1,10,2,12,3,9]
  | 3, 7 => row [9,4,8,5,7,6,12,0,14,1,11,2,13,3,10]
  | 3, 8 => row [5,10,4,8,7,9,6,13,0,15,1,12,2,14,3,11]
  | 3, 9 => row [10,5,11,4,8,7,9,6,14,0,16,1,13,2,15,3,12]
  | 3, 10 => row [10,7,9,8,4,12,5,11,6,15,0,17,1,14,2,16,3,13]
  | 4, 1 => row [6,0,9,1,8,4,7,2,5,3]
  | 4, 2 => row [1,10,0,8,7,4,9,2,6,3,5]
  | 4, 3 => row [5,6,8,0,11,1,10,4,9,2,7,3]
  | 4, 4 => row [5,7,6,9,0,12,1,11,4,10,2,8,3]
  | 4, 5 => row [8,5,7,6,10,0,13,1,12,4,11,2,9,3]
  | 4, 6 => row [8,7,5,9,6,11,0,14,1,13,4,12,2,10,3]
  | 4, 7 => row [9,7,8,5,10,6,12,0,15,1,14,4,13,2,11,3]
  | 4, 8 => row [7,9,8,11,5,10,6,13,0,16,1,15,4,14,2,12,3]
  | 4, 9 => row [10,7,9,8,12,5,11,6,14,0,17,1,16,4,15,2,13,3]
  | 4, 10 => row [8,10,9,12,7,11,5,13,6,15,0,18,1,17,4,16,2,14,3]
  | 5, 1 => row [9,0,10,2,8,1,6,3,7,4,5]
  | 5, 2 => row [1,11,0,9,6,4,5,10,2,8,3,7]
  | 5, 3 => row [11,1,12,0,9,6,4,5,10,2,8,3,7]
  | 5, 4 => row [2,12,1,13,0,9,4,6,7,11,3,10,5,8]
  | 5, 5 => row [12,2,13,1,14,0,9,4,6,7,11,3,10,5,8]
  | 5, 6 => row [7,6,8,5,9,14,0,15,2,13,1,11,3,12,4,10]
  | 5, 7 => row [6,8,7,10,5,9,15,0,16,2,14,1,12,3,13,4,11]
  | 5, 8 => row [10,5,11,7,8,6,9,16,0,17,2,15,1,13,3,14,4,12]
  | 5, 9 => row [5,12,6,11,7,10,8,9,17,0,18,2,16,1,14,3,15,4,13]
  | 5, 10 => row [5,13,6,12,7,11,8,10,9,18,0,19,2,17,1,15,3,16,4,14]
  | 6, 1 => row [10,0,11,2,8,1,9,4,7,3,6,5]
  | 6, 2 => row [1,12,0,10,4,5,8,6,11,2,9,3,7]
  | 6, 3 => row [12,1,13,0,10,4,5,8,6,11,2,9,3,7]
  | 6, 4 => row [2,13,1,14,0,10,4,6,9,5,12,3,11,7,8]
  | 6, 5 => row [13,2,14,1,15,0,10,4,6,9,5,12,3,11,7,8]
  | 6, 6 => row [8,7,9,6,10,15,0,16,2,13,1,14,4,12,3,11,5]
  | 6, 7 => row [7,9,8,11,6,10,16,0,17,2,14,1,15,4,13,3,12,5]
  | 6, 8 => row [11,6,12,8,9,7,10,17,0,18,2,15,1,16,4,14,3,13,5]
  | 6, 9 => row [6,13,7,12,8,11,9,10,18,0,19,2,16,1,17,4,15,3,14,5]
  | 6, 10 => row [6,14,7,13,8,12,9,11,10,19,0,20,2,17,1,18,4,16,3,15,5]
  | 7, 1 => row [11,0,12,2,6,5,7,4,10,1,9,3,8]
  | 7, 2 => row [1,13,0,11,4,7,9,5,6,12,2,10,3,8]
  | 7, 3 => row [13,1,14,0,11,4,7,9,5,6,12,2,10,3,8]
  | 7, 4 => row [2,14,1,15,0,11,8,9,4,10,6,13,3,12,5,7]
  | 7, 5 => row [14,2,15,1,16,0,11,8,9,4,10,6,13,3,12,5,7]
  | 7, 6 => row [3,15,2,16,1,17,0,11,5,10,12,8,7,14,4,13,6,9]
  | 7, 7 => row [8,9,7,10,6,11,17,0,18,2,12,5,13,4,16,1,15,3,14]
  | 7, 8 => row [10,8,9,6,12,7,11,18,0,19,2,13,5,14,4,17,1,16,3,15]
  | 7, 9 => row [7,12,6,13,9,10,8,11,19,0,20,2,14,5,15,4,18,1,17,3,16]
  | 7, 10 => row [13,6,14,8,12,7,10,9,11,20,0,21,2,15,5,16,4,19,1,18,3,17]
  | 8, 1 => row [12,0,13,2,9,3,11,1,10,5,8,4,7,6]
  | 8, 2 => row [1,14,0,12,6,8,7,4,9,5,13,2,11,3,10]
  | 8, 3 => row [14,1,15,0,12,6,8,7,4,9,5,13,2,11,3,10]
  | 8, 4 => row [2,15,1,16,0,12,4,9,8,6,10,7,14,3,13,5,11]
  | 8, 5 => row [15,2,16,1,17,0,12,4,9,8,6,10,7,14,3,13,5,11]
  | 8, 6 => row [3,16,2,17,1,18,0,12,9,8,10,5,11,7,15,4,14,6,13]
  | 8, 7 => row [9,10,8,11,7,12,18,0,19,2,15,3,17,1,16,5,14,4,13,6]
  | 8, 8 => row [11,9,10,7,13,8,12,19,0,20,2,16,3,18,1,17,5,15,4,14,6]
  | 8, 9 => row [8,13,7,14,10,11,9,12,20,0,21,2,17,3,19,1,18,5,16,4,15,6]
  | 8, 10 => row [14,7,15,9,13,8,11,10,12,21,0,22,2,18,3,20,1,19,5,17,4,16,6]
  | 9, 1 => row [13,0,14,2,11,1,12,4,10,3,8,5,9,6,7]
  | 9, 2 => row [1,15,0,13,6,9,7,8,4,10,5,14,2,12,3,11]
  | 9, 3 => row [15,1,16,0,13,6,9,7,8,4,10,5,14,2,12,3,11]
  | 9, 4 => row [2,16,1,17,0,13,9,7,8,11,4,12,6,15,3,14,5,10]
  | 9, 5 => row [16,2,17,1,18,0,13,9,7,8,11,4,12,6,15,3,14,5,10]
  | 9, 6 => row [3,17,2,18,1,19,0,13,9,10,8,11,5,12,7,16,4,15,6,14]
  | 9, 7 => row [17,3,18,2,19,1,20,0,13,9,10,8,11,5,12,7,16,4,15,6,14]
  | 9, 8 => row [10,9,11,8,12,7,13,20,0,21,2,18,1,19,4,17,3,15,5,16,6,14]
  | 9, 9 => row [9,12,10,11,7,14,8,13,21,0,22,2,19,1,20,4,18,3,16,5,17,6,15]
  | 9, 10 => row [9,12,10,11,15,7,14,8,13,22,0,23,2,20,1,21,4,19,3,17,5,18,6,16]
  | 10, 1 => row [14,0,15,2,12,1,13,4,10,3,11,6,9,5,8,7]
  | 10, 2 => row [1,16,0,14,4,8,9,7,10,5,12,6,15,2,13,3,11]
  | 10, 3 => row [16,1,17,0,14,4,8,9,7,10,5,12,6,15,2,13,3,11]
  | 10, 4 => row [2,17,1,18,0,14,8,7,11,9,12,4,13,6,16,3,15,5,10]
  | 10, 5 => row [17,2,18,1,19,0,14,8,7,11,9,12,4,13,6,16,3,15,5,10]
  | 10, 6 => row [3,18,2,19,1,20,0,14,5,9,11,10,13,8,15,7,17,4,16,6,12]
  | 10, 7 => row [18,3,19,2,20,1,21,0,14,5,9,11,10,13,8,15,7,17,4,16,6,12]
  | 10, 8 => row [11,10,12,9,13,8,14,21,0,22,2,19,1,20,4,17,3,18,6,16,5,15,7]
  | 10, 9 => row [10,13,11,12,8,15,9,14,22,0,23,2,20,1,21,4,18,3,19,6,17,5,16,7]
  | 10, 10 => row [10,13,11,12,16,8,15,9,14,23,0,24,2,21,1,22,4,19,3,20,6,18,5,17,7]
  | 11, 1 => row [15,0,16,2,13,1,14,4,8,7,9,6,12,3,11,5,10]
  | 11, 2 => row [1,17,0,15,4,9,8,10,7,11,5,13,6,16,2,14,3,12]
  | 11, 3 => row [17,1,18,0,15,4,9,8,10,7,11,5,13,6,16,2,14,3,12]
  | 11, 4 => row [2,18,1,19,0,15,8,12,7,9,10,13,4,14,6,17,3,16,5,11]
  | 11, 5 => row [18,2,19,1,20,0,15,8,12,7,9,10,13,4,14,6,17,3,16,5,11]
  | 11, 6 => row [3,19,2,20,1,21,0,15,5,11,12,9,14,10,8,16,7,18,4,17,6,13]
  | 11, 7 => row [19,3,20,2,21,1,22,0,15,5,11,12,9,14,10,8,16,7,18,4,17,6,13]
  | 11, 8 => row [4,20,3,21,2,22,1,23,0,15,6,12,11,13,10,14,9,16,8,19,5,18,7,17]
  | 11, 9 => row [11,12,10,13,9,14,8,15,23,0,24,2,21,1,22,4,16,7,17,6,20,3,19,5,18]
  | 11, 10 => row [13,11,12,9,14,10,16,8,15,24,0,25,2,22,1,23,4,17,7,18,6,21,3,20,5,19]
  | 12, 1 => row [16,0,17,2,14,1,15,4,11,5,13,3,12,7,10,6,9,8]
  | 12, 2 => row [1,18,0,16,4,14,9,8,10,7,11,5,13,6,17,2,15,3,12]
  | 12, 3 => row [18,1,19,0,16,4,14,9,8,10,7,11,5,13,6,17,2,15,3,12]
  | 12, 4 => row [2,19,1,20,0,16,10,9,11,8,12,7,14,4,15,6,18,3,17,5,13]
  | 12, 5 => row [19,2,20,1,21,0,16,10,9,11,8,12,7,14,4,15,6,18,3,17,5,13]
  | 12, 6 => row [3,20,2,21,1,22,0,16,5,12,10,11,14,8,13,9,17,7,19,4,18,6,15]
  | 12, 7 => row [20,3,21,2,22,1,23,0,16,5,12,10,11,14,8,13,9,17,7,19,4,18,6,15]
  | 12, 8 => row [4,21,3,22,2,23,1,24,0,16,10,15,12,14,13,6,17,9,18,8,20,5,19,7,11]
  | 12, 9 => row [12,13,11,14,10,15,9,16,24,0,25,2,22,1,23,4,19,5,21,3,20,7,18,6,17,8]
  | 12, 10 => row [14,12,13,10,15,11,17,9,16,25,0,26,2,23,1,24,4,20,5,22,3,21,7,19,6,18,8]
  | _, _ => fun _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finiteCert (m : Fin 12) (c : Fin 10) :
    Checked ((c.val+1)+(m.val+1)) (finiteRow (m.val+1) (c.val+1)) ∧
      finiteRow (m.val+1) (c.val+1) (c.val+1)=0 := by
  revert c m
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- Zero at any internal point on the long arm of a spider with two two-edge arms. -/
theorem internal (m c : Nat) (hm : 0<m) (hc : 0<c) : Internal m c := by
  have finite (a : m≤12) (b : c≤10) : Internal m c := by
    let i : Fin 12 := ⟨m-1,by omega⟩
    let j : Fin 10 := ⟨c-1,by omega⟩
    have cert := finiteCert i j
    rw [show i.val+1=m by dsimp [i]; omega,show j.val+1=c by dsimp [j]; omega] at cert
    exact ⟨_,validOf cert.1,cert.2⟩
  by_cases big : 5≤m
  · apply largeMiddle m c big hc
    intro _ r
    by_cases large : 13≤m
    · exact shortMiddle large r
    · exact finite (by omega) (by omega)
  · by_cases long : 11≤c
    · exact smallLong ⟨hm,by omega⟩ long
    · exact finite (by omega) (by omega)

theorem internal_or_tip (m c : Nat) (hm : 0<m) : Internal m c := by
  by_cases zero : c=0
  · subst c; simpa only [Internal,Nat.zero_add] using tipZero m
  · exact internal m c hm (by omega)

end GracefulTrees.TwoShortInternal

namespace GracefulTrees

abbrev two_short_spider (m c : Nat) : RootedPattern where
  size := c+m+4
  root := ⟨c,by omega⟩
  edge := fun i => (⟨TwoShortInternal.parent (c+m) i.val,by
    unfold TwoShortInternal.parent; have h := i.isLt; split <;> omega⟩,i.succ)

theorem two_short_spider_internal_zero (m c : Nat) (hm : 0<m) :
    Nonempty (RootedLabeling (two_short_spider m c)) := by
  obtain ⟨f,F,h⟩ := TwoShortInternal.internal_or_tip m c hm
  let label (v : Fin (c+m+5)) : Fin (c+m+5) := ⟨f v.val,F.bound _ v.isLt⟩
  exact ⟨⟨label,fun i j eq => Fin.ext (F.inj _ _ i.isLt j.isLt (congrArg Fin.val eq)),
    Fin.ext h,fun i => F.pos i.val i.isLt,fun i j eq => Fin.ext (F.distinct _ _ i.isLt j.isLt eq)⟩⟩

end GracefulTrees
