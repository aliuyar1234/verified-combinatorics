import GracefulTrees.BoundedSpiders

namespace GracefulTrees.PathArithmetic

abbrev Seq := Nat → Nat
def weight (f : Seq) (i : Nat) := absDiff (f i) (f (i+1))
structure Good (n : Nat) (f : Seq) : Prop where
  bound : ∀ i, i < n → f i < n
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  distinct : ∀ i j, i+1 < n → j+1 < n → weight f i = weight f j → i = j

def Cross (c x y : Nat) := (x ≤ c ∧ c < y) ∨ (y ≤ c ∧ c < x)
def Alpha (n : Nat) (f : Seq) (c : Nat) := ∀ i, i+1 < n → Cross c (f i) (f (i+1))

private theorem weightBounds {n f} (F : Good n f) {i} (hi : i+1<n) :
    0 < weight f i ∧ weight f i < n := by
  have := F.bound i (by omega)
  have := F.bound (i+1) hi
  have ne : f i ≠ f (i+1) := fun h => by have := F.inj _ _ (by omega) hi h; omega
  unfold weight absDiff
  split <;> omega

def zig (n i : Nat) := if i%2=0 then i/2 else n-1-i/2
private theorem zigWeight {i n} (hi : i+1<n) : weight (zig n) i = n-1-i := by
  unfold weight absDiff zig
  (repeat' split) <;> omega

theorem zigGood (n : Nat) : Good n (zig n) := by
  constructor
  · intro i hi; unfold zig; split <;> omega
  · intro i j hi hj h; unfold zig at h; split at h <;> split at h <;> omega
  · intro i j hi hj h; rw [zigWeight hi, zigWeight hj] at h; omega

theorem zigAlpha (n : Nat) : Alpha n (zig n) ((n-1)/2) := by
  intro i hi; unfold Cross zig; (repeat' split) <;> omega

def rev (n : Nat) (f : Seq) (i : Nat) := f (n-1-i)
private theorem revWeight {i n f} (h : i+1<n) : weight (rev n f) i = weight f (n-2-i) := by
  have h₁ : n-1-i = n-2-i+1 := by omega
  have h₂ : n-1-(i+1) = n-2-i := by omega
  simp only [weight, rev, h₁, h₂, absDiff]
  split <;> split <;> omega

theorem revGood {n f} (F : Good n f) : Good n (rev n f) := by
  constructor
  · intro i hi; exact F.bound _ (by omega)
  · intro i j hi hj h; have := F.inj _ _ (by omega) (by omega) h; omega
  · intro i j hi hj h; rw [revWeight hi, revWeight hj] at h
    have := F.distinct _ _ (by omega) (by omega) h; omega

theorem revAlpha {n f c} (C : Alpha n f c) : Alpha n (rev n f) c := by
  intro i hi
  have h := C (n-2-i) (by omega)
  rw [show n-2-i+1=n-1-i by omega] at h
  unfold rev
  rw [show n-1-(i+1)=n-2-i by omega]
  exact h.elim Or.inr Or.inl

def comp (n : Nat) (f : Seq) (i : Nat) := n-1-f i
private theorem compWeight {i n f} (F : Good n f) (hi : i+1<n) :
    weight (comp n f) i = weight f i := by
  have := F.bound i (by omega); have := F.bound (i+1) hi
  unfold weight comp absDiff
  split <;> split <;> omega

theorem compGood {n f} (F : Good n f) : Good n (comp n f) := by
  constructor
  · intro i hi; unfold comp; omega
  · intro i j hi hj h; have := F.bound i hi; have := F.bound j hj
    apply F.inj i j hi hj; unfold comp at h; omega
  · intro i j hi hj h; rw [compWeight F hi, compWeight F hj] at h
    exact F.distinct _ _ hi hj h

theorem compAlpha {n f c} (F : Good n f) (C : Alpha n f c) : Alpha n (comp n f) (n-2-c) := by
  intro i hi; have := F.bound i (by omega); have := F.bound (i+1) hi
  have h := C i hi; unfold Cross at *; unfold comp; omega

def inv (n c : Nat) (f : Seq) (i : Nat) := if f i ≤ c then c-f i else n+c-f i

theorem invAlpha {n c f} (F : Good n f) (C : Alpha n f c) : Alpha n (inv n c f) c := by
  intro i hi; have := F.bound i (by omega); have := F.bound (i+1) hi
  have h := C i hi; unfold Cross at *; unfold inv; (repeat' split) <;> omega

private theorem invWeight {n c f i} (F : Good n f) (C : Alpha n f c) (hi : i+1<n) :
    weight (inv n c f) i = n-weight f i := by
  have := F.bound i (by omega); have := F.bound (i+1) hi
  have h := C i hi; unfold Cross at h; unfold weight absDiff inv; (repeat' split) <;> omega

theorem invGood {n c f} (F : Good n f) (C : Alpha n f c) (hc : c<n) : Good n (inv n c f) := by
  constructor
  · intro i hi; have := F.bound i hi; unfold inv; split <;> omega
  · intro i j hi hj h; have := F.bound i hi; have := F.bound j hj
    apply F.inj _ _ hi hj; unfold inv at h; split at h <;> split at h <;> omega
  · intro i j hi hj h; rw [invWeight F C hi, invWeight F C hj] at h
    have := weightBounds F hi; have := weightBounds F hj
    apply F.distinct _ _ hi hj; omega

def lift (c m x : Nat) := if x ≤ c then x else x+m
def graft (p m c : Nat) (f g : Seq) (i : Nat) :=
  if i<p then lift c m (f i) else c+1+g (i-p)

private theorem leftWeight {p m c f g i} (C : Alpha p f c) (hi : i+1<p) :
    weight (graft p m c f g) i = m+weight f i := by
  have h := C i hi; unfold Cross at h
  simp only [weight, graft, ite_eq_left hi, ite_eq_left (show i<p by omega), lift, absDiff]
  (repeat' split) <;> omega

private theorem rightWeight {p m c f g i} (hi : p≤i) :
    weight (graft p m c f g) i = weight g (i-p) := by
  simp only [weight, graft, ite_eq_right (show ¬i<p by omega), ite_eq_right (show ¬i+1<p by omega),
    show i+1-p=i-p+1 by omega, absDiff]
  split <;> split <;> omega

def Link (p m c : Nat) (f g : Seq) :=
  absDiff (lift c m (f (p-1))) (c+1+g 0) = m

theorem graftGood {p m c f g} (F : Good p f) (G : Good m g) (C : Alpha p f c)
    (hc : c<p) (hm : 0<m) (link : Link p m c f g) : Good (p+m) (graft p m c f g) := by
  have mid : weight (graft p m c f g) (p-1) = m := by
    simpa [weight, graft, show p-1+1=p by omega, show p-1<p by omega, Link] using link
  constructor
  · intro i hi; by_cases l : i<p
    · have := F.bound i l; simp only [graft, ite_eq_left l, lift]; split <;> omega
    · have := G.bound (i-p) (by omega); simp only [graft, ite_eq_right l]; omega
  · intro i j hi hj h
    by_cases a : i<p <;> by_cases b : j<p <;> simp only [graft, a, b,
      ite_true, ite_false] at h
    · apply F.inj _ _ a b; unfold lift at h; split at h <;> split at h <;> omega
    · have := G.bound (j-p) (by omega); unfold lift at h; split at h <;> omega
    · have := G.bound (i-p) (by omega); unfold lift at h; split at h <;> omega
    · have := G.inj _ _ (by omega) (by omega) (show g (i-p)=g (j-p) by omega); omega
  · have info (i : Nat) (hi : i+1<p+m) :
        (i+1<p ∧ weight (graft p m c f g) i = m+weight f i ∧ 0<weight f i) ∨
        (i=p-1 ∧ weight (graft p m c f g) i=m) ∨
        (p≤i ∧ weight (graft p m c f g) i = weight g (i-p) ∧ weight g (i-p)<m) := by
      by_cases a : i+1<p
      · exact Or.inl ⟨a, leftWeight C a, (weightBounds F a).1⟩
      · by_cases b : p≤i
        · exact Or.inr (Or.inr ⟨b, rightWeight b, (weightBounds G (by omega)).2⟩)
        · have e : i=p-1 := by omega
          exact Or.inr (Or.inl ⟨e,e ▸ mid⟩)
    intro i j hi hj eq
    rcases info i hi with ⟨a,b,d⟩ | ⟨a,b⟩ | ⟨a,b,d⟩ <;>
      rcases info j hj with ⟨e,k,l⟩ | ⟨e,k⟩ | ⟨e,k,l⟩ <;> try omega
    · exact F.distinct i j a e (by omega)
    · have := G.distinct (i-p) (j-p) (by omega) (by omega) (by omega); omega

theorem graftAlpha {p m c b f g} (C : Alpha p f c) (B : Alpha m g b) (hb : b<m)
    (opp : (f (p-1)≤c ∧ b<g 0) ∨ (c<f (p-1) ∧ g 0≤b)) :
    Alpha (p+m) (graft p m c f g) (c+1+b) := by
  intro i hi
  by_cases a : i+1<p
  · have h := C i a; unfold Cross at *
    simp only [graft, ite_eq_left a, ite_eq_left (show i<p by omega), lift]
    rcases h with h | h <;> (repeat' split) <;> omega
  · by_cases d : p≤i
    · have h := B (i-p) (by omega); unfold Cross at *
      simp only [graft, ite_eq_right (show ¬i<p by omega), ite_eq_right (show ¬i+1<p by omega),
        show i+1-p = i-p+1 by omega]; omega
    · have e : i = p-1 := by omega
      rw [← e] at opp
      simp only [Cross, graft, ite_eq_left (show i<p by omega), ite_eq_right a,
        show i+1-p=0 by omega, lift]
      split <;> omega

def oddBlock (r m : Nat) (g : Seq) :=
  graft (2*r+1) m r (rev (2*r+1) (zig (2*r+1))) (comp m g)

theorem oddGood {r m g} (G : Good m g) (h : g 0=r) (hm : r<m) :
    Good (2*r+1+m) (oddBlock r m g) := by
  apply graftGood (revGood (zigGood _)) (compGood G)
  · simpa using revAlpha (zigAlpha (2*r+1))
  · omega
  · omega
  · simp [Link, rev, zig, comp, lift, h, absDiff]; omega

theorem oddAlpha {r m g} (G : Good m g) (C : Alpha m g ((m-1)/2))
    (h : g 0=r) (hm : 2*r+1≤m) (hs : 2≤m) :
    Alpha (2*r+1+m) (oddBlock r m g) ((2*r+1+m-1)/2) := by
  rw [show (2*r+1+m-1)/2 = r+1+(m-2-(m-1)/2) by omega]
  apply graftAlpha _ (compAlpha G C) (by omega)
  · left; simp [rev, zig, comp, h]; omega
  · simpa using revAlpha (zigAlpha (2*r+1))

private theorem oddFirst (r m : Nat) (g : Seq) : oddBlock r m g 0 = r := by
  simp [oddBlock, graft, rev, lift, zig]

def lastLabel (n r : Nat) := if n%2=1 then (n-1)/2-r else n/2+r

private theorem evenFrame {r m g} (G : Good m g) (C : Alpha m g ((m-1)/2))
    (h : g 0=r) (tail : g (m-1)=lastLabel m r) (hm : 2*r+1≤m) :
    ∃ f, Good (2*r+2+m) f ∧ Alpha (2*r+2+m) f ((2*r+2+m-1)/2) ∧ f 0=r ∧ f (2*r+2+m-1)=lastLabel (2*r+2+m) r := by
  let p := 2*r+2
  let f := inv p r (zig p)
  have z : Alpha p (zig p) r := by
    have eq : (p-1)/2=r := by dsimp [p]; omega
    simpa [eq] using zigAlpha p
  have last : f (p-1)=2*r+1 := by
    dsimp [f,p,inv,zig]; (repeat' split) <;> omega
  refine ⟨graft p m r f g, graftGood (invGood (zigGood p) z (by omega))
    G (invAlpha (zigGood p) z) (by omega) (by omega) ?_, ?_, ?_, ?_⟩
  · unfold Link; rw [last,h]; unfold lift absDiff; (repeat' split) <;> omega
  · rw [show (2*r+2+m-1)/2=r+1+(m-1)/2 by omega]
    apply graftAlpha (invAlpha (zigGood p) z) C (by omega)
    right; change r<f (p-1) ∧ _; rw [last,h]; omega
  · simp [graft,p,f,inv,zig,lift]
  · have ge : ¬2*r+2+m-1<p := by dsimp [p]; omega
    simp only [graft,ite_eq_right ge,show 2*r+2+m-1-p=m-1 by dsimp [p]; omega,tail,lastLabel]
    (repeat' split) <;> omega

/-- An alpha path starting at any low label except the nonzero midpoint of order 4r+1. -/
theorem alphaStartEnds (n r : Nat) (hn : 0<n) (hr : r≤(n-1)/2) (ok : r=0 ∨ n≠4*r+1) :
    ∃ f, Good n f ∧ Alpha n f ((n-1)/2) ∧ f 0=r ∧ f (n-1)=lastLabel n r := by
  by_cases hz : r=0
  · exact ⟨zig n, zigGood n, zigAlpha n, by simp [zig,hz],by unfold zig lastLabel; (repeat' split) <;> omega⟩
  by_cases large : (n-1)/2 < 2*r
  · let s := (n-1)/2-r
    have hs : s<r := by dsimp [s]; omega
    obtain ⟨f,F,C,h,tail⟩ := alphaStartEnds n s hn (by dsimp [s]; omega) (by dsimp [s]; omega)
    refine ⟨inv n ((n-1)/2) f, invGood F C (by omega), invAlpha F C, ?_,?_⟩
    · rw [inv,h]; dsimp [s]; split <;> omega
    · rw [inv,tail]; unfold lastLabel s; (repeat' split) <;> omega
  by_cases odd : n=4*r+2 ∨ n=6*r+3
  · let m := n-(2*r+1)
    obtain ⟨f,F,C,h,tail⟩ := alphaStartEnds m r (by dsimp [m]; omega) (by dsimp [m]; omega)
      (by dsimp [m]; omega)
    have eq : n=2*r+1+m := by dsimp [m]; omega
    rw [eq]
    refine ⟨_, oddGood F h (by dsimp [m]; omega),
      oddAlpha F C h (by dsimp [m]; omega) (by dsimp [m]; omega), oddFirst _ _ _,?_⟩
    have hm : 0<m := by dsimp [m]; omega
    simp only [oddBlock,graft,ite_eq_right (show ¬2*r+1+m-1<2*r+1 by omega),
      show 2*r+1+m-1-(2*r+1)=m-1 by omega,comp,tail,lastLabel]
    (repeat' split) <;> dsimp [m] at * <;> omega
  · let m := n-(2*r+2)
    obtain ⟨f,F,C,h,tail⟩ := alphaStartEnds m r (by dsimp [m]; omega) (by dsimp [m]; omega)
      (by dsimp [m]; omega)
    have eq : n=2*r+2+m := by dsimp [m]; omega
    rw [eq]
    exact evenFrame F C h tail (by dsimp [m]; omega)
termination_by n+r
decreasing_by all_goals simp_wf <;> omega

theorem alphaStart (n r : Nat) (hn : 0<n) (hr : r≤(n-1)/2) (ok : r=0 ∨ n≠4*r+1) :
    ∃ f, Good n f ∧ Alpha n f ((n-1)/2) ∧ f 0=r := by
  obtain ⟨f,F,C,h,_⟩ := alphaStartEnds n r hn hr ok
  exact ⟨f,F,C,h⟩

theorem ordinaryStart (n r : Nat) (hr : r<n) : ∃ f, Good n f ∧ f 0=r := by
  have low (s : Nat) (hs : s≤(n-1)/2) : ∃ f, Good n f ∧ f 0=s := by
    by_cases ok : s=0 ∨ n≠4*s+1
    · obtain ⟨f,F,_,h⟩ := alphaStart n s (by omega) hs ok
      exact ⟨f,F,h⟩
    · obtain ⟨g,G,_,h⟩ := alphaStart (2*s) (s-1) (by omega) (by omega) (by omega)
      have start : comp (2*s) g 0=s := by simp only [comp,h]; omega
      rw [show n=2*s+1+2*s by omega]
      exact ⟨_, oddGood (compGood G) start (by omega), oddFirst _ _ _⟩
  by_cases h : r≤(n-1)/2
  · exact low r h
  · obtain ⟨f,F,first⟩ := low (n-1-r) (by omega)
    exact ⟨comp n f, compGood F, by simp only [comp,first]; omega⟩

def Junction (d e : Nat) := ∃ f c, Good (d+e+1) f ∧ Alpha (d+e+1) f c ∧
  f d=0 ∧ c≤(d+e)/2

private theorem ofCertificate (d e c : Nat) (f : Seq)
    (h : (∀ i : Fin (d+e+1), f i < d+e+1) ∧
      (∀ i j : Fin (d+e+1), f i=f j → i=j) ∧
      (∀ i j : Fin (d+e), weight f i=weight f j → i=j) ∧
      (∀ i : Fin (d+e), (f i≤c ∧ c<f (i.val+1)) ∨ (f (i.val+1)≤c ∧ c<f i)) ∧
      f d=0 ∧ c≤(d+e)/2) : Junction d e := by
  refine ⟨f,c,⟨?_,?_,?_⟩,?_,h.2.2.2.2⟩
  · intro i hi; exact h.1 ⟨i,hi⟩
  · intro i j hi hj eq; exact congrArg Fin.val (h.2.1 ⟨i,hi⟩ ⟨j,hj⟩ eq)
  · intro i j hi hj eq; exact congrArg Fin.val (h.2.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ eq)
  · intro i hi; exact h.2.2.2.1 ⟨i,by omega⟩

private theorem junction35 : Junction 3 5 :=
  ofCertificate 3 5 3 (fun i => [7,2,6,0,8,1,4,3,5][i]?.getD 0) (by decide)

private theorem junction66 : Junction 6 6 :=
  ofCertificate 6 6 6 (fun i => [4,10,3,11,1,12,0,9,5,8,6,7,2][i]?.getD 0) (by decide)

private theorem longPrefix {d e r s f} (he : 2≤e) (F : Good (d+2) f)
    (C : Alpha (d+2) f r) (hc : r=d/2) (zero : f d=0) (last : f (d+1)=r+1+s)
    (hs : s≤(e-2)/2) (ok : s=0 ∨ e-1≠4*s+1) : Junction d e := by
  obtain ⟨g,G,B,h⟩ := alphaStart (e-1) s (by omega) (by omega) ok
  have eq : d+e+1=d+2+(e-1) := by omega
  refine ⟨graft (d+2) (e-1) r f g, r+1+(e-2)/2, ?_, ?_, ?_, by omega⟩
  · rw [eq]; apply graftGood F G C (by omega) (by omega)
    simp only [Link,show d+2-1=d+1 by omega,last,h,lift,absDiff]
    (repeat' split) <;> omega
  · rw [eq]; apply graftAlpha C (by simpa [Nat.sub_sub] using B) (by omega)
    right; rw [show d+2-1=d+1 by omega,last,h]; omega
  · simp [graft,show d<d+2 by omega,zero,lift]

private theorem sortedJunction (d e : Nat) (ord : d≤e) (ok : d≠2 ∨ e≠2) : Junction d e := by
  by_cases base : d=0
  · subst d
    exact ⟨zig _,_,zigGood _,zigAlpha _,by simp [zig],by omega⟩
  by_cases near : d=1
  · subst d
    exact ⟨comp _ (zig _), _, compGood (zigGood _),compAlpha (zigGood _) (zigAlpha _),
      by simp [comp,zig],by omega⟩
  let r := d/2
  by_cases equal : d=e ∧ d%2=0
  · by_cases six : d=6
    · obtain ⟨rfl,_⟩ := equal; subst d; exact junction66
    obtain ⟨g,G,B,h⟩ := alphaStart (d-1) 1 (by omega) (by omega) (by omega)
    let p := oddBlock 1 (d-1) g
    have eq : d+2=2*1+1+(d-1) := by omega
    have P : Good (d+2) p := eq ▸ oddGood G h (by omega)
    have A : Alpha (d+2) p ((d+2-1)/2) := eq ▸ oddAlpha G B h (by omega) (by omega)
    let f := comp (d+2) (rev (d+2) p)
    have end0 : p 0=1 := oddFirst _ _ _
    have end1 : p 1=d+1 := by
      simp [p,oddBlock,graft,lift,rev,zig]; omega
    apply longPrefix (r:=r) (s:=r-1) (f:=f) (by omega) (compGood (revGood P))
    · have H := compAlpha (revGood P) (revAlpha A)
      rw [show d+2-2-(d+2-1)/2=r by dsimp [r]; omega] at H; exact H
    · rfl
    · simp only [f,comp,rev,show d+2-1-d=1 by omega,end1]; omega
    · simp only [f,comp,rev,show d+2-1-(d+1)=0 by omega,end0,r]; omega
    · dsimp [r]; omega
    · dsimp [r]; omega
  by_cases bad : e=4*r+1
  · by_cases three : d=3
    · have : e=5 := by dsimp [r] at bad; omega
      subst d; subst e; exact junction35
    let f := comp (d+2) (rev (d+2) (zig (d+2)))
    apply longPrefix (r:=r) (s:=d-r) (f:=f) (by omega) (compGood (revGood (zigGood _)))
    · have H := compAlpha (revGood (zigGood (d+2))) (revAlpha (zigAlpha (d+2)))
      rw [show d+2-2-(d+2-1)/2=r by dsimp [r]; omega] at H; exact H
    · rfl
    · simp [f,comp,rev,zig]
    · simp [f,comp,rev,zig,r]; omega
    · dsimp [r] at *; omega
    · dsimp [r] at *; omega
  obtain ⟨g,G,B,h⟩ := alphaStart e r (by omega) (by dsimp [r]; omega) (Or.inr bad)
  let f := rev (d+1) (zig (d+1))
  have F := revGood (zigGood (d+1))
  have C : Alpha (d+1) f r := by simpa [r,f] using revAlpha (zigAlpha (d+1))
  have z : f d=0 := by simp [f,rev,zig]
  have eq : d+e+1=d+1+e := by omega
  refine ⟨graft (d+1) e r f (comp e g),r+1+(e-2-(e-1)/2),?_,?_,?_,by dsimp [r]; omega⟩
  · rw [eq]; apply graftGood F (compGood G) C (by dsimp [r]; omega) (by omega)
    change absDiff (lift r e (f (d+1-1))) (r+1+comp e g 0)=e
    simp [z,lift,comp,h,absDiff]; dsimp [r] at *; omega
  · rw [eq]; apply graftAlpha C (compAlpha G B) (by omega)
    left; simp [z,comp,h]; dsimp [r] at *; omega
  · simp [graft,z,lift]

theorem junction (d e : Nat) (ok : d≠2 ∨ e≠2) : Junction d e := by
  by_cases ord : d≤e
  · exact sortedJunction _ _ ord ok
  obtain ⟨f,c,F,C,h,b⟩ := sortedJunction e d (by omega) (by omega)
  rw [show e+d=d+e by omega] at F C b
  exact ⟨rev _ f,c,revGood F,revAlpha C,by simpa [rev,show d+e+1-1-d=e by omega],b⟩

end GracefulTrees.PathArithmetic

namespace GracefulTrees

/-- A path with its prescribed junction labeled zero, for all allowable end distances. -/
theorem alpha_path_prescribed_zero (d e : Nat) (ok : d≠2 ∨ e≠2) :
    ∃ (F : RootedLabeling (junctionPath d e)) (c : Fin (d+e+1)),
      CrossesCut F c.val ∧ c.val≤(d+e)/2 := by
  obtain ⟨f,c,F,C,z,b⟩ := PathArithmetic.junction d e ok
  let label (v : Fin (d+e+1)) : Fin (d+e+1) := ⟨f v.val,F.bound _ v.isLt⟩
  refine ⟨⟨label,fun a b h => Fin.ext (F.inj _ _ a.isLt b.isLt (congrArg Fin.val h)),
    Fin.ext z,?_,?_⟩,⟨c,by omega⟩,?_,b⟩
  · intro i; have hi : i.val < d+e := i.isLt
    have ne : f i.val ≠ f (i.val+1) := fun h => by
      have := F.inj _ _ (by omega) (by omega) h; omega
    change 0<absDiff (f i.val) (f (i.val+1)); unfold absDiff; split <;> omega
  · intro i j eq; exact Fin.ext (F.distinct _ _ (by have : i.val < d+e := i.isLt; omega)
      (by have : j.val < d+e := j.isLt; omega) eq)
  · intro i; exact C _ (by have : i.val < d+e := i.isLt; change i.val+1<d+e+1; omega)

end GracefulTrees
