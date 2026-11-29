import TreePacking.DiameterThree
import TreePacking.SpiderSeeds

namespace TreePacking.SpiderPairs
open HalfPacking

abbrev Pattern := Nat → Nat → Prop
private def edge (a b x y : Nat) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)
private def half (k : Nat) : Pattern := fun a b => a≠b ∧ k-1 ≤ a+b

/-- Attach a path of length two to the marked endpoint. -/
def graft (k tip : Nat) (p : Pattern) : Pattern := fun x y =>
  (x<k ∧ y<k ∧ p x y) ∨ edge tip k x y ∨ edge k (k+1) x y

def topSize (s : Nat) := 8+2*s
def midSize (s : Nat) := 6+2*s
def restSize (s : Nat) := 4+2*s
def tip (k : Nat → Nat) : Nat → Nat | 0 => 0 | s+1 => k s+1

/-- Grow the marked arm of the larger member of the selected pair. -/
def upper (q : Seed) : Nat → Pattern
  | 0 => fun a b => Catalog.bitEdge (seedData q).topMask a b = true
  | s+1 => graft (topSize s) (tip topSize s) (upper q s)

/-- Grow the marked arm of the smaller member at the same rate. -/
def middle (q : Seed) : Nat → Pattern
  | 0 => fun a b => Catalog.bitEdge (seedData q).midMask a b = true
  | s+1 => graft (midSize s) (tip midSize s) (middle q s)

private abbrev Colour := Nat → Nat → Nat

private structure Draw (k n : Nat) (p : Pattern) (col : Colour) (c : Nat) where
  f : Nat → Nat
  bound : ∀ a : Fin k, f a < n
  inj : ∀ a b : Fin k, f a=f b → a=b
  paint : ∀ a b : Fin k, p a b → n-1 ≤ f a+f b ∧ col (f a) (f b)=c

private structure Block (q : Seed) (s : Nat) where
  col : Colour
  a : Draw (topSize s) (topSize s) (upper q s) col 0
  b : Draw (midSize s) (topSize s) (middle q s) col 1
  r : Draw (restSize s) (topSize s) (half (restSize s)) col 2
  x : Nat
  spare : Nat
  xb : x < topSize s
  sb : spare < topSize s
  apart : let v := a.f (tip topSize s)
          let w := b.f (tip midSize s)
          v≠w ∧ v≠x ∧ v≠spare ∧ w≠x ∧ w≠spare ∧ x≠spare
  outR : ∀ i : Fin (restSize s), r.f i ≠ a.f (tip topSize s) ∧
    r.f i ≠ b.f (tip midSize s) ∧ r.f i ≠ x ∧ r.f i ≠ spare
  outB : ∀ i : Fin (midSize s), b.f i ≠ a.f (tip topSize s) ∧ b.f i ≠ x

private instance (k a b) : Decidable (half k a b) := inferInstanceAs (Decidable (_ ∧ _))
private instance (q : Seed) (a b) : Decidable (upper q 0 a b) := inferInstanceAs (Decidable (_ = true))
private instance (q : Seed) (a b) : Decidable (middle q 0 a b) := inferInstanceAs (Decidable (_ = true))

private def initialColour (q : Seed) (a b : Nat) :=
  if Catalog.bitEdge (seedData q).topMask a b then 0
  else if Catalog.bitEdge (seedData q).midColour a b then 1 else 2

private def initial (q : Seed) : Block q 0 where
  col := initialColour q
  a := ⟨id,by decide,by decide,by revert q; decide +kernel⟩
  b := ⟨Catalog.digit (seedData q).midMap,by revert q; decide +kernel,
    by revert q; decide +kernel,by revert q; decide +kernel⟩
  r := ⟨Catalog.digit (seedData q).restMap,by revert q; decide +kernel,
    by revert q; decide +kernel,by revert q; decide +kernel⟩
  x := (seedData q).unused
  spare := (seedData q).spare
  xb := by revert q; decide +kernel
  sb := by revert q; decide +kernel
  apart := by revert q; decide +kernel
  outR := by revert q; decide +kernel
  outB := by revert q; decide +kernel

private def newColour (n v w x : Nat) (old : Colour) (a b : Nat) :=
  if a=n+1 ∨ b=n+1 then
    let other := if a=n+1 then b else a
    if other=0 ∨ other=v+1 then 0 else if other=w+1 ∨ other=x+1 then 1 else 2
  else old (a-1) (b-1)

private def appendMap (k n z : Nat) (f : Nat → Nat) (x : Nat) :=
  if x<k then f x+1 else if x=k then n+1 else z

private def growDraw {k n t z c old new p} (D : Draw k n p old c)
    (ht : t<k) (hz : z<n+1) (unused : ∀ i : Fin k, D.f i+1≠z)
    (inside : ∀ i j : Fin n, new (i.val+1) (j.val+1)=old i j)
    (outside : ∀ x, x=D.f t+1 ∨ x=z → new (n+1) x=c ∧ new x (n+1)=c) :
    Draw (k+2) (n+2) (graft k t p) new c := by
  let f := appendMap k n z D.f
  have bound (i) (hi : i<k) : D.f i < n := D.bound ⟨i,hi⟩
  have zero (i) (hi : i<k) : D.f i+1 ≠ z := unused ⟨i,hi⟩
  refine ⟨f,?_,?_,?_⟩
  · intro i; dsimp [f,appendMap]; split <;> (first | split <;> omega | exact Nat.add_lt_add_of_lt_of_le (bound _ ‹_›) (by omega))
  · intro i j eq
    by_cases hi : i.val<k <;> by_cases hj : j.val<k
    · have e : D.f i=D.f j := by simpa [f,appendMap,hi,hj] using eq
      exact Fin.ext (congrArg (Fin.val (n:=k)) (D.inj ⟨_,hi⟩ ⟨_,hj⟩ e))
    all_goals simp only [f,appendMap] at eq
    · have := bound _ hi; have := zero _ hi
      simp [hi,hj] at eq; split at eq <;> omega
    · have := bound _ hj; have := zero _ hj
      simp [hi,hj] at eq; split at eq <;> omega
    · simp [hi,hj] at eq; split at eq <;> split at eq <;> omega
  · intro i j e
    rcases e with ⟨hi,hj,e⟩|e|e
    · obtain ⟨sum,paint⟩ := D.paint ⟨_,hi⟩ ⟨_,hj⟩ e
      dsimp only at sum paint
      have col : new (D.f i+1) (D.f j+1) = old (D.f i) (D.f j) := inside ⟨_,bound _ hi⟩ ⟨_,bound _ hj⟩
      simp [f,appendMap,hi,hj]; exact ⟨by omega,col.trans paint⟩
    · rcases e with ⟨h,g⟩|⟨h,g⟩
      · simp [f,appendMap,← h,← g,ht,(outside _ (Or.inl rfl)).2]
      · simp [f,appendMap,← h,← g,ht,(outside _ (Or.inl rfl)).1]
    · rcases e with ⟨h,g⟩|⟨h,g⟩
      · simp [f,appendMap,← h,← g,show ¬ k+1<k by omega,(outside _ (Or.inr rfl)).1]
      · simp [f,appendMap,← h,← g,show ¬ k+1<k by omega,(outside _ (Or.inr rfl)).2]

private def restMap (k n z : Nat) (f : Nat → Nat) (i : Nat) :=
  if i=0 then z+1 else if i=k+1 then n+1 else f (i-1)+1

private def growRest {k n z old new} (D : Draw k n (half k) old 2)
    (hk : 0<k) (hz : z<n) (unused : ∀ i : Fin k, D.f i≠z)
    (inside : ∀ i j : Fin n, new (i.val+1) (j.val+1)=old i j)
    (outside : ∀ x, x=z ∨ (∃ i : Fin k,D.f i=x) → new (n+1) (x+1)=2 ∧ new (x+1) (n+1)=2) :
    Draw (k+2) (n+2) (half (k+2)) new 2 := by
  let f := restMap k n z D.f
  have oldBound (i : Fin (k+2)) (h : i.val≠k+1) : D.f (i.val-1)<n := D.bound ⟨i.val-1,by omega⟩
  have oldDis (i : Fin (k+2)) (h : i.val≠k+1) : D.f (i.val-1)≠z := unused ⟨i.val-1,by omega⟩
  have border (i : Fin (k+2)) (g : i.val≠k+1) :
      new (n+1) (f i)=2 ∧ new (f i) (n+1)=2 := by
    by_cases b : i.val=0
    · simpa [f,restMap,b] using outside z (Or.inl rfl)
    · simpa [f,restMap,b,g] using outside _ (Or.inr ⟨⟨i.val-1,by omega⟩,rfl⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro i; dsimp [f,restMap]; split <;> (first | omega | split <;> (first | omega | have := oldBound i ‹_›; omega))
  · intro i j eq
    by_cases a : i.val=0 <;> by_cases b : j.val=0 <;> by_cases c : i.val=k+1 <;> by_cases d : j.val=k+1
    all_goals simp [f,restMap,a,b,c,d] at eq
    all_goals try have := oldBound i c
    all_goals try have := oldBound j d
    all_goals try have := oldDis i c
    all_goals try have := oldDis j d
    all_goals try omega
    have e := D.inj ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ (by dsimp only; omega)
    have ep := congrArg (Fin.val (n:=k)) e; dsimp only at ep; omega
  · intro i j e
    obtain ⟨ne,sum⟩ := e
    by_cases a : i.val=k+1
    · have b : j.val≠k+1 := by omega
      have fi : f i=n+1 := by simp [f,restMap,a]
      rw [fi]; exact ⟨by omega,(border j b).1⟩
    by_cases b : j.val=k+1
    · have fj : f j=n+1 := by simp [f,restMap,b]
      rw [fj]; exact ⟨by omega,(border i a).2⟩
    have ai : i.val≠0 := by omega
    have bj : j.val≠0 := by omega
    have ep : half k (i.val-1) (j.val-1) := ⟨by omega,by omega⟩
    obtain ⟨le,col⟩ := D.paint ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ ep
    dsimp only at le col
    have paint := inside ⟨_,oldBound i a⟩ ⟨_,oldBound j b⟩
    dsimp only at paint
    simp [f,restMap,ai,bj,a,b]; exact ⟨by omega,paint.trans col⟩

private theorem topTip (s) : tip topSize s < topSize s := by
  cases s <;> simp [tip,topSize] <;> omega
private theorem midTip (s) : tip midSize s < midSize s := by
  cases s <;> simp [tip,midSize] <;> omega

private def lift {q s} (D : Block q s) : Block q (s+1) := by
  let n := topSize s
  let v := D.a.f (tip topSize s)
  let w := D.b.f (tip midSize s)
  let col := newColour n v w D.x D.col
  have vb : v<n := D.a.bound ⟨_,topTip s⟩
  have wb : w<n := D.b.bound ⟨_,midTip s⟩
  have xb : D.x<n := D.xb
  have sb : D.spare<n := D.sb
  obtain ⟨vw,vx,vs,wx,ws,xs⟩ := D.apart
  change v≠w at vw; change v≠D.x at vx; change v≠D.spare at vs
  change w≠D.x at wx; change w≠D.spare at ws
  have inside (i j : Fin n) : col (i.val+1) (j.val+1)=D.col i j := by
    simp [col,newColour,show i.val≠n by omega,show j.val≠n by omega]
  have sel (i : Nat) (h : i<n+1) :
      col (n+1) i = (if i=0 ∨ i=v+1 then 0 else if i=w+1 ∨ i=D.x+1 then 1 else 2) ∧
      col i (n+1) = (if i=0 ∨ i=v+1 then 0 else if i=w+1 ∨ i=D.x+1 then 1 else 2) := by
    simp [col,newColour,show i≠n+1 by omega]
  let A := growDraw (new:=col) D.a (topTip s) (z:=0) (by omega) (by simp) inside (by
    intro x h; change x=v+1 ∨ x=0 at h; rcases h with rfl|rfl
    · simpa using sel (v+1) (by omega)
    · simpa using sel 0 (by omega))
  let B := growDraw (new:=col) D.b (midTip s) (z:=D.x+1) (by omega)
    (fun i => by have h := (D.outB i).2; omega) inside (by
      intro x h; change x=w+1 ∨ x=D.x+1 at h
      rcases h with rfl|rfl
      · simpa [Ne.symm vw] using sel (w+1) (by omega)
      · simpa [Ne.symm vx] using sel (D.x+1) (by omega))
  let R := growRest (new:=col) D.r (by unfold restSize; omega) sb (fun i => (D.outR i).2.2.2) inside (by
    intro x h
    rcases h with rfl|⟨i,rfl⟩
    · simpa [Ne.symm vs,Ne.symm ws,Ne.symm xs] using sel (D.spare+1) (by omega)
    · obtain ⟨a,b,c,_⟩ := D.outR i
      have bound : D.r.f i<n := D.r.bound i
      simpa [v,w,a,b,c] using sel (D.r.f i+1) (by omega))
  have topEq : topSize (s+1)=n+2 := by dsimp [topSize,n]; omega
  have midEq : midSize (s+1)=midSize s+2 := by simp [midSize,Nat.mul_add,Nat.add_assoc]
  have restEq : restSize (s+1)=restSize s+2 := by simp [restSize,Nat.mul_add,Nat.add_assoc]
  let retype {k m k' m' p c} (h : k=k') (g : m=m') (draw : Draw k m p col c) :
      Draw k' m' p col c := ⟨draw.f,fun i => g ▸ draw.bound (i.cast h.symm),
        fun i j eq => Fin.ext (congrArg (Fin.val (n:=k)) (draw.inj (i.cast h.symm) (j.cast h.symm) eq)),
        fun i j e => by have z := draw.paint (i.cast h.symm) (j.cast h.symm) e; simpa [g] using z⟩
  let r' : Draw (restSize (s+1)) (topSize (s+1)) (half (restSize (s+1))) col 2 :=
    ⟨R.f,fun i => by rw [topEq]; exact R.bound (i.cast restEq),fun i j h =>
      Fin.ext (congrArg (Fin.val (n:=restSize s+2)) (R.inj (i.cast restEq) (j.cast restEq) h)),
      fun i j e => by
        have h := R.paint (i.cast restEq) (j.cast restEq) (by simpa only [restEq,Fin.val_cast] using e)
        simpa only [topEq,Fin.val_cast] using h⟩
  refine ⟨col,retype topEq.symm topEq.symm A,retype midEq.symm topEq.symm B,r',v+1,w+1,
    by omega,by omega,?_,?_,?_⟩
  · change let nv := appendMap n n 0 D.a.f (n+1)
           let nw := appendMap (midSize s) n (D.x+1) D.b.f (midSize s+1)
           nv≠nw ∧ nv≠v+1 ∧ nv≠w+1 ∧ nw≠v+1 ∧ nw≠w+1 ∧ v+1≠w+1
    simp [appendMap,show ¬ n+1<n by omega,show ¬ midSize s+1<midSize s by omega]; omega
  · intro i
    change let dest := restMap (restSize s) n D.spare D.r.f i
           dest≠appendMap n n 0 D.a.f (n+1) ∧
           dest≠appendMap (midSize s) n (D.x+1) D.b.f (midSize s+1) ∧ dest≠v+1 ∧ dest≠w+1
    simp [appendMap,show ¬ n+1<n by omega,show ¬ midSize s+1<midSize s by omega,restMap]
    split <;> (first | omega | split <;> (first | omega |
      have le := i.isLt
      have h := D.outR ⟨i.val-1,by omega⟩
      change D.r.f (i.val-1)≠v ∧ D.r.f (i.val-1)≠w ∧ D.r.f (i.val-1)≠D.x ∧ _ at h; omega))
  · intro i
    change let dest := appendMap (midSize s) n (D.x+1) D.b.f i
           dest≠appendMap n n 0 D.a.f (n+1) ∧ dest≠v+1
    simp [appendMap,show ¬ n+1<n by omega]
    split
    · have h := (D.outB ⟨i.val,‹_›⟩).1; change D.b.f i≠v at h; omega
    · split <;> omega

private def block (q : Seed) : (s : Nat) → Block q s
  | 0 => initial q
  | s+1 => lift (block q s)

/-- An injective labelling by the vertices of the given spider pattern. -/
structure Labels {k} (t : FinGraph k) (p : Pattern) where
  f : Fin k → Fin k
  inj : ∀ u v, f u=f v → u=v
  edges : ∀ u v, t.adj u v=true → p (f u) (f v)

private structure Placement {k} (t : FinGraph k) (n : Nat) (col : Colour) (mark : Nat) where
  f : Fin k → Fin n
  inj : ∀ u v, f u=f v → u=v
  paint : ∀ u v, t.adj u v=true → n-1 ≤ (f u).val+(f v).val ∧ col (f u) (f v)=mark

private def place {k l n p col c} {t : FinGraph l} (eq : l=k) (D : Draw k n p col c)
    (L : Labels t p) : Placement t n col c where
  f u := ⟨D.f (L.f u),D.bound ((L.f u).cast eq)⟩
  inj u v h := L.inj _ _ (Fin.ext (congrArg (Fin.val (n:=k)) (D.inj ((L.f u).cast eq)
    ((L.f v).cast eq) (congrArg Fin.val h))))
  paint u v e := D.paint ((L.f u).cast eq) ((L.f v).cast eq) (L.edges _ _ e)

private def recolour {k n col c d} {t : FinGraph k} (X : Placement t n col c)
    (h : d=c) : Placement t n col d :=
  ⟨X.f,X.inj,fun u v e => ⟨(X.paint u v e).1,((X.paint u v e).2).trans h.symm⟩⟩

private theorem addBlock {n} {T : Catalog.Family n} {q s}
    (top : ∀ i : Fin n, i.val+1=topSize s → Nonempty (Labels (T i) (upper q s)))
    (mid : ∀ i : Fin n, i.val+1=midSize s → Nonempty (Labels (T i) (middle q s)))
    (prev : Packed T (restSize s)) : Nonempty (Packed T (topSize s)) := by
  classical
  let D := block q s
  let mark (i : Fin n) := if i.val+1=topSize s then 0 else if i.val+1=midSize s then 1 else 2
  have small (i : Fin n) (h : Active (topSize s) i)
      (a : i.val+1≠topSize s) (b : i.val+1≠midSize s) : Active (restSize s) i := by
    unfold Active topSize midSize restSize at *; omega
  let low (i : Fin n) (hi : Active (restSize s) i) : Placement (T i) (topSize s) D.col 2 :=
    ⟨fun u => ⟨D.r.f (prev.f i hi u),D.r.bound _⟩,
     fun u v e => prev.inj i hi _ _ (D.r.inj _ _ (congrArg Fin.val e)),
     fun u v e => D.r.paint _ _ ⟨fun h => by
       have eq := prev.inj i hi _ _ (Fin.ext h); subst v; simp [(T i).loopless] at e,
       prev.edge i hi _ _ e⟩⟩
  let positioned (i : Fin n) (h : Active (topSize s) i) : Placement (T i) (topSize s) D.col (mark i) :=
    if a : i.val+1=topSize s then
      recolour (place a D.a (Classical.choice (top i a))) (by simp only [mark,if_pos a])
    else if b : i.val+1=midSize s then
      recolour (place b D.b (Classical.choice (mid i b))) (by simp only [mark,if_neg a,if_pos b])
    else recolour (low i (small i h a b)) (by simp only [mark,if_neg a,if_neg b])
  refine ⟨⟨fun i h => (positioned i h).f,fun i h => (positioned i h).inj,
    fun i h u v e => ((positioned i h).paint u v e).1,?_⟩⟩
  intro i hi j hj u v x y ne e d ex ey
  have eq : mark i=mark j := by
    have p := ((positioned i hi).paint u v e).2
    rw [ex,ey] at p
    exact p.symm.trans ((positioned j hj).paint x y d).2
  have diff : i.val≠j.val := fun he => ne (Fin.ext he)
  have distinct : topSize s ≠ midSize s := by unfold topSize midSize; omega
  have lower : i.val+1≠topSize s ∧ i.val+1≠midSize s ∧ j.val+1≠topSize s ∧ j.val+1≠midSize s := by
    unfold mark at eq
    split at eq <;> split at eq <;> (repeat' split at eq) <;> omega
  obtain ⟨a,b,c,f⟩ := lower
  simp [positioned,a,b,c,f,low,recolour] at ex ey
  exact prev.sep i _ j _ _ _ _ _ ne e d (D.r.inj _ _ ex) (D.r.inj _ _ ey)

/-- Read one parity from largest to smallest. A single slot takes a path or
    double star; a double slot takes the two specified three-legged spiders. -/
inductive Blocks {n} (T : Catalog.Family n) : Nat → Prop where
  | empty : Blocks T 0
  | single {k} : 0<k →
      (∀ i : Fin n, i.val+1=k → (T i).IsTree ∧ ((T i).leafCount≤2 ∨ (T i).DiamAtMost 3)) →
      Blocks T (k-2) → Blocks T k
  | spiders (q : Seed) (s : Nat) :
      (∀ i : Fin n, i.val+1=topSize s → Nonempty (Labels (T i) (upper q s))) →
      (∀ i : Fin n, i.val+1=midSize s → Nonempty (Labels (T i) (middle q s))) →
      Blocks T (restSize s) → Blocks T (topSize s)

private theorem packedBlocks {n k} {T : Catalog.Family n} (h : Blocks T k) (le : k≤n) :
    Nonempty (Packed T k) := by
  induction h with
  | empty =>
    have abs (i : Fin n) : ¬Active 0 i := by simp [Active]
    exact ⟨⟨fun i h => False.elim (abs i h),fun i h => False.elim (abs i h),
      fun i h => False.elim (abs i h),fun i h => False.elim (abs i h)⟩⟩
  | single pos slot _ ih =>
    obtain ⟨prev⟩ := ih (by omega)
    apply extend (by omega) le _ prev
    intro i hi
    rcases slot i hi with ⟨ht,hl|hd⟩
    · exact pathStep ht hl
    · exact DiameterThree.step ht hd
  | spiders q s top mid _ ih =>
    obtain ⟨prev⟩ := ih (by unfold restSize topSize at *; omega)
    exact addBlock top mid prev

theorem packing {n} (T : Catalog.Family n) (a : Blocks T n) (b : Blocks T (n-1)) : PacksIntoKn T := by
  obtain ⟨A⟩ := packedBlocks a (by omega)
  obtain ⟨B⟩ := packedBlocks b (by omega)
  exact merge A B

/-- At order 8+4m one can choose a marked pair independently at each of
    the m+1 even blocks. Odd orders and the two smallest even orders can
    independently be paths or trees of diameter at most three. -/
theorem consecutiveBlocks (m : Nat) (T : Catalog.Family (8+4*m)) (choice : Nat → Seed)
    (ordinary : ∀ i : Fin (8+4*m), (i.val+1)%2=1 ∨ i.val+1≤4 →
      (T i).IsTree ∧ ((T i).leafCount≤2 ∨ (T i).DiamAtMost 3))
    (larger : ∀ j, j≤m → ∀ i : Fin (8+4*m), i.val+1=8+4*j →
      Nonempty (Labels (T i) (upper (choice j) (2*j))))
    (smaller : ∀ j, j≤m → ∀ i : Fin (8+4*m), i.val+1=6+4*j →
      Nonempty (Labels (T i) (middle (choice j) (2*j)))) : PacksIntoKn T := by
  have plain (k : Nat) (h : k%2=1 ∨ k≤4) : Blocks T k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases z : k=0
      · subst k; exact .empty
      exact .single (by omega) (fun i e => ordinary i (by omega)) (ih (k-2) (by omega) (by omega))
  have even (j : Nat) (hj : j≤m) : Blocks T (8+4*j) := by
    induction j with
    | zero =>
      exact .spiders (choice 0) 0 (larger 0 (by omega)) (smaller 0 (by omega)) (plain 4 (by decide))
    | succ j ih =>
      have b := Blocks.spiders (T:=T) (choice (j+1)) (2*(j+1))
        (fun i h => larger _ hj i (by unfold topSize at h; omega))
        (fun i h => smaller _ hj i (by unfold midSize at h; omega))
      have prev := ih (by omega)
      rw [show restSize (2*(j+1)) = 8+4*j by unfold restSize; omega,
          show topSize (2*(j+1)) = 8+4*(j+1) by unfold topSize; omega] at b
      exact b prev
  exact packing T (even m (by omega)) (plain _ (by omega))

end TreePacking.SpiderPairs
