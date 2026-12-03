import Tihany.CliqueExchange

namespace Tihany.Solution

variable {n : Nat} {G : FinGraph n}

private inductive Walk (G : FinGraph n) (x : Fin n) : Fin n → Nat → Prop
  | nil : Walk G x x 0
  | step {y z d} : Walk G x y d → G.adj y z = true → Walk G x z (d+1)

private theorem appendW {x y z : Fin n} {a b} (w : Walk G x y a) (v : Walk G y z b) :
    Walk G x z (a+b) := by
  induction v with
  | nil => exact w
  | step _ e ih => exact .step ih e

private theorem reverseW {x y : Fin n} {a} (w : Walk G x y a) : Walk G y x a := by
  induction w with
  | nil => exact .nil
  | step _ e ih =>
    rw [G.symm] at e
    simpa [Nat.add_comm] using appendW (.step .nil e) ih

private def Reach (G : FinGraph n) (x y : Fin n) := ∃ d, Walk G x y d

private theorem odd_walk (h : ¬ G.HasColoring 2) : ∃ d, d%2 = 1 ∧ ∃ x, Walk G x x d := by
  classical
  apply Classical.byContradiction
  intro none
  let root (x : Fin n) := Classical.choose (show ∃ r, Reach G r x from ⟨x,0,.nil⟩)
  have reach (x : Fin n) : Reach G (root x) x :=
    Classical.choose_spec (show ∃ r, Reach G r x from ⟨x,0,.nil⟩)
  let dist (x : Fin n) := (reach x).choose
  have path (x : Fin n) : Walk G (root x) x (dist x) := (reach x).choose_spec
  apply h
  refine ⟨fun x => ⟨dist x % 2, by omega⟩, ?_⟩
  intro x y e eq
  have sets : (fun r => Reach G r x) = (fun r => Reach G r y) := by
    funext r
    apply propext
    constructor
    · rintro ⟨d,p⟩
      exact ⟨d+1,.step p e⟩
    · rintro ⟨d,p⟩
      exact ⟨d+1,.step p (G.symm _ _ ▸ e)⟩
  have same : root x = root y := by unfold root; congr 1
  have back := reverseW (path y)
  rw [← same] at back
  have loop := appendW (.step (path x) e) back
  have par := congrArg (Fin.val (n := 2)) eq
  change dist x % 2 = dist y % 2 at par
  exact none ⟨_,by omega,_,loop⟩

private theorem minimal_nat (P : Nat → Prop) (d : Nat) (hd : P d) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  by_cases h : ∃ j, j < d ∧ P j
  · obtain ⟨j,lt,hj⟩ := h
    exact minimal_nat P j hj
  · exact ⟨d,hd,fun j hj => by apply Nat.le_of_not_gt; exact fun lt => h ⟨j,lt,hj⟩⟩
termination_by d

private theorem sequenceW {x y : Fin n} {d} (w : Walk G x y d) :
    ∃ f : Nat → Fin n, f 0 = x ∧ f d = y ∧ ∀ i, i < d → G.adj (f i) (f (i+1)) = true := by
  induction w with
  | nil => exact ⟨fun _ => _,rfl,rfl,by omega⟩
  | @step y z d w e ih =>
    obtain ⟨f,start,last,edges⟩ := ih
    let g (i : Nat) := if i ≤ d then f i else z
    refine ⟨g,by simpa [g] using start, by simp [g,show ¬ d+1 ≤ d by omega], ?_⟩
    intro i hi
    by_cases eq : i = d
    · subst i
      simpa [g,last,show ¬ d+1 ≤ d by omega] using e
    · simpa [g,show i ≤ d by omega,show i+1 ≤ d by omega] using edges i (by omega)

private theorem segment (f : Nat → Fin n) (i m : Nat)
    (edges : ∀ j, i ≤ j → j < i+m → G.adj (f j) (f (j+1)) = true) :
    Walk G (f i) (f (i+m)) m := by
  induction m with
  | zero => exact .nil
  | succ m ih => exact .step (ih (fun j a b => edges j a (by omega))) (edges _ (by omega) (by omega))

private theorem triangle {x y z : Fin n} (a : G.adj x y = true)
    (b : G.adj y z = true) (c : G.adj z x = true) : G.HasClique 3 := by
  let f (i : Fin 3) := match i.val with | 0 => x | 1 => y | _ => z
  have adj (i j : Fin 3) (ne : i ≠ j) : G.adj (f i) (f j) = true := by
    have xy := G.symm x y
    have yz := G.symm y z
    have zx := G.symm z x
    match i,j with
    | ⟨0,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ | ⟨2,_⟩,⟨2,_⟩ => exact False.elim (ne rfl)
    | ⟨0,_⟩,⟨1,_⟩ => exact a
    | ⟨1,_⟩,⟨2,_⟩ => exact b
    | ⟨2,_⟩,⟨0,_⟩ => exact c
    | ⟨1,_⟩,⟨0,_⟩ => exact xy ▸ a
    | ⟨2,_⟩,⟨1,_⟩ => exact yz ▸ b
    | ⟨0,_⟩,⟨2,_⟩ => exact zx ▸ c
  refine ⟨f,fun i j h eq => ?_,adj⟩
  have e := adj i j h
  simp [eq,G.loopless] at e

/-- One color class of the complement can reuse the palette on S if each
    outside vertex misses some color among its neighbors in S. -/
theorem reuse_palette {S : Fin n → Bool} {p k : Nat}
    (base : {x // S x = true} → Fin p)
    (proper : ∀ x y, G.adj x.val y.val = true → base x ≠ base y)
    (miss : ∀ x, S x = false → ∃ j, ∀ y, G.adj x y.val = true → j ≠ base y)
    (out : G.HasColoringOn (fun v => !S v) (k+1)) : G.HasColoring (p+k) := by
  classical
  obtain ⟨col,ok⟩ := out
  let sub (x : Fin n) (h : S x ≠ true) : {x // (!S x) = true} := ⟨x,by simpa using h⟩
  let paint (x : Fin n) : Fin p := if h : S x = true then base ⟨x,h⟩ else
    (miss x (by simpa using h)).choose
  have fromInside (x y : Fin n) (hx : S x = true) (e : G.adj x y = true) : paint x ≠ paint y := by
    by_cases hy : S y = true
    · simpa [paint,hx,hy] using proper ⟨x,hx⟩ ⟨y,hy⟩ e
    · simp only [paint,dite_eq_left hx,dite_eq_right hy]
      exact Ne.symm ((miss y (by simpa using hy)).choose_spec ⟨x,hx⟩ (G.symm _ _ ▸ e))
  let old (x : Fin n) : Option (Fin k) := if h : S x = true then none else
    let c := col (sub x h)
    if lt : c.val < k then some ⟨c.val,lt⟩ else none
  have last (x) (h : S x ≠ true) (ho : old x = none) : (col (sub x h)).val = k := by
    by_cases lt : (col (sub x h)).val < k
    · simp [old,h,lt] at ho
    · have := (col (sub x h)).isLt
      omega
  have low (x y) (hx : old x = none) (hy : old y = none) (e : G.adj x y = true) :
      paint x ≠ paint y := by
    by_cases a : S x = true
    · exact fromInside x y a e
    by_cases b : S y = true
    · exact Ne.symm (fromInside y x b (G.symm _ _ ▸ e))
    exact False.elim (ok (sub x a) (sub y b) e (Fin.ext ((last x a hx).trans (last y b hy).symm)))
  have retained (x c) (hc : old x = some c) : ∃ h, (col (sub x h)).val = c.val := by
    by_cases h : S x = true
    · simp [old,h] at hc
    · refine ⟨h,?_⟩
      simp only [old,dite_eq_right h] at hc
      split at hc
      · exact congrArg Fin.val (Option.some.inj hc)
      · contradiction
  let total (x : Fin n) : Fin (p+k) := match old x with
    | none => ⟨(paint x).val, by have := (paint x).isLt; omega⟩
    | some c => ⟨p+c.val, by omega⟩
  refine ⟨total,?_⟩
  intro x y e eq
  have v := congrArg (Fin.val (n := p+k)) eq
  cases a : old x with
  | none =>
    cases b : old y with
    | none => exact low x y a b e (Fin.ext (by simpa [total,a,b] using v))
    | some c => simp [total,a,b] at v; have := (paint x).isLt; omega
  | some c =>
    cases b : old y with
    | none => simp [total,a,b] at v; have := (paint y).isLt; omega
    | some d =>
      obtain ⟨hx,ex⟩ := retained _ _ a
      obtain ⟨hy,ey⟩ := retained _ _ b
      apply ok (sub x hx) (sub y hy) e
      apply Fin.ext
      simp [total,a,b] at v
      omega

/-- A p-chromatic side with fewer than p neighbors from each outside
    vertex can be removed at a cost of at most p-1 colors. -/
theorem split_of_sparse_boundary (G : FinGraph n) (p k : Nat) (S : Fin n → Bool)
    (hchi : G.ChromaticAtLeast (p+k+1)) (lo : G.ChromaticOnAtLeast S p)
    (upper : G.HasColoringOn S p)
    (sparse : ∀ x, S x = false → ¬∃ f : Fin p → Fin n,
      (∀ i j, i ≠ j → f i ≠ f j) ∧ ∀ i, S (f i) = true ∧ G.adj x (f i) = true) :
    G.IsTihanySplittable p (k+2) := by
  classical
  obtain ⟨base,proper⟩ := upper
  have miss (x : Fin n) (hx : S x = false) :
      ∃ j, ∀ y, G.adj x y.val = true → j ≠ base y := by
    apply Classical.byContradiction
    intro full
    have rep (j : Fin p) : ∃ y, base y = j ∧ G.adj x y.val = true := by
      apply Classical.byContradiction
      exact fun none => full ⟨j,fun y e eq => none ⟨y,eq.symm,e⟩⟩
    apply sparse x hx
    refine ⟨fun j => (rep j).choose.val,?_,fun j => ⟨(rep j).choose.property,(rep j).choose_spec.2⟩⟩
    intro i j ne eq
    exact ne ((rep i).choose_spec.1.symm.trans
      ((congrArg base (Subtype.ext eq)).trans (rep j).choose_spec.1))
  refine ⟨S,lo,?_⟩
  intro c hc ⟨col,ok⟩
  have out : G.HasColoringOn (fun v => !S v) (k+1) :=
    ⟨fun x => (col x).castLE (by omega), fun x y e eq =>
      ok x y e (Fin.ext (congrArg (Fin.val (n := k+1)) eq))⟩
  exact hchi (p+k) (by omega) (reuse_palette base proper miss out)

private theorem odd_side {L : Nat} (odd : L%2=1) (f : Nat → Fin n)
    (closed : f L = f 0) (edges : ∀ i, i<L → G.adj (f i) (f (i+1)) = true)
    {S : Fin n → Bool} (mem : ∀ i, i < L → S (f i) = true) : G.ChromaticOnAtLeast S 3 := by
  intro c hc ⟨col,proper⟩
  have inc (i : Nat) (hi : i ≤ L) : S (f i) = true := by
    by_cases lt : i < L
    · exact mem i lt
    · have eq : i=L := by omega
      rw [eq,closed]
      exact mem 0 (by omega)
  let tone (i : Nat) (h : i ≤ L) := (col ⟨f i,inc i h⟩).val
  have alternating (i) (hi : i ≤ L) : (tone i hi + i)%2 = tone 0 (by omega) %2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have ne := proper ⟨f i,inc i (by omega)⟩ ⟨f (i+1),inc (i+1) hi⟩ (edges i (by omega))
      have diff : tone i (by omega) ≠ tone (i+1) hi := fun eq => ne (Fin.ext eq)
      have h1 : tone i (by omega) < c := (col _).isLt
      have h2 : tone (i+1) hi < c := (col _).isLt
      omega
  have par := alternating L (by omega)
  have same : tone L (by omega) = tone 0 (by omega) := by simp [tone,closed]
  omega


/-- A shortest odd walk supplies a three-chromatic side whose palette
    extends to each individual vertex. Every selected vertex meets an edge. -/
theorem odd_palette (G : FinGraph n) (free : ¬ G.HasClique 3) (nonbip : ¬ G.HasColoring 2) :
    ∃ S : Fin n → Bool, G.ChromaticOnAtLeast S 3 ∧
      (∀ x, S x = true → ∃ y, G.adj x y = true) ∧
      ∃ base : {x // S x = true} → Fin 3,
        (∀ u v, G.adj u.val v.val = true → base u ≠ base v) ∧
        ∀ z, S z = false → ∃ j, ∀ y, G.adj z y.val = true → j ≠ base y := by
  classical
  let P (d : Nat) := d%2 = 1 ∧ ∃ x, Walk G x x d
  obtain ⟨d,hd⟩ := odd_walk nonbip
  obtain ⟨L,⟨odd,x,w⟩,minimal⟩ := minimal_nat P d hd
  obtain ⟨f,fx,fl,edges⟩ := sequenceW w
  have closed : f L = f 0 := fl.trans fx.symm
  let shade (i : Nat) : Fin 3 := if i+1=L then 2 else ⟨i%2,by omega⟩
  have path (i j : Nat) (ij : i ≤ j) (jl : j ≤ L) : Walk G (f i) (f j) (j-i) := by
    have eq : i+(j-i)=j := by omega
    simpa only [eq] using segment (G := G) f i (j-i) (fun a _ h => edges a (by omega))
  have diff (i j : Nat) (ij : i ≤ j) (jl : j < L) (e : G.adj (f j) (f i) = true) :
      shade i ≠ shade j := by
    intro eq
    have val := congrArg (Fin.val (n := 3)) eq
    by_cases last : j+1=L
    · by_cases same : i=j
      · simp [same,G.loopless] at e
      · simp [shade,last,show i+1≠L by omega] at val
        omega
    · have il : i+1≠L := by omega
      simp [shade,il,last] at val
      have cycle := (path i j ij (by omega)).step e
      have := minimal (j-i+1) ⟨by omega,_,cycle⟩
      omega
  let S (v : Fin n) := decide (∃ i, i<L ∧ f i=v)
  have loc (v : {v // S v = true}) : ∃ i, i<L ∧ f i=v.val := by simpa [S] using v.property
  let base (v : {v // S v = true}) := shade (loc v).choose
  have proper (u v) (e : G.adj u.val v.val = true) : base u ≠ base v := by
    have a := (loc u).choose_spec
    have b := (loc v).choose_spec
    rw [← a.2, ← b.2] at e
    by_cases le : (loc u).choose ≤ (loc v).choose
    · exact diff _ _ le b.1 (G.symm _ _ ▸ e)
    · exact Ne.symm (diff _ _ (by omega) a.1 e)
  have interior (z : Fin n) (last : G.adj z (f (L-1)) = true) (i : Nat)
      (hi : i+1 < L) (near : G.adj z (f i) = true) : 0 < i ∧ i+2 < L := by
    have endEdge := edges (L-1) (by omega)
    rw [show L-1+1=L by omega,closed] at endEdge
    constructor
    · by_cases zero : i=0
      · subst i
        exact False.elim (free (triangle last endEdge (G.symm _ _ ▸ near)))
      · omega
    · by_cases eq : i+2=L
      · have next := edges i (by omega)
        rw [show i+1=L-1 by omega] at next
        exact False.elim (free (triangle near next (G.symm _ _ ▸ last)))
      · omega
  have short (z : Fin n) (i j : Nat) (hi : 0<i) (ij : i≤j) (hj : j+2<L)
      (opposite : i%2≠j%2) (a : G.adj z (f i) = true) (b : G.adj z (f j) = true) : False := by
    have loop := (appendW (.step .nil a) (path i j ij (by omega))).step (G.symm _ _ ▸ b)
    have := minimal (1+(j-i)+1) ⟨by omega,_,loop⟩
    omega
  have miss (z : Fin n) (_ : S z = false) :
      ∃ j, ∀ y, G.adj z y.val = true → j ≠ base y := by
    apply Classical.byContradiction
    intro full
    have witness (c : Fin 3) : ∃ i, i<L ∧ shade i=c ∧ G.adj z (f i) = true := by
      by_cases found : ∃ y, G.adj z y.val = true ∧ c=base y
      · obtain ⟨y,e,eq⟩ := found
        exact ⟨_,(loc y).choose_spec.1,eq.symm,by simpa only [(loc y).choose_spec.2] using e⟩
      · exact False.elim (full ⟨c,fun y e eq => found ⟨y,e,eq⟩⟩)
    obtain ⟨i,il,ci,ei⟩ := witness 0
    obtain ⟨j,jl,cj,ej⟩ := witness 1
    obtain ⟨r,rl,cr,er⟩ := witness 2
    have colorVal (a) : (shade a).val = if a+1=L then 2 else a%2 := by
      by_cases h : a+1=L <;> simp [shade,h]
    have vi := congrArg (Fin.val (n := 3)) ci
    have vj := congrArg (Fin.val (n := 3)) cj
    have vr := congrArg (Fin.val (n := 3)) cr
    rw [colorVal] at vi vj vr
    change (if i+1=L then 2 else i%2)=0 at vi
    change (if j+1=L then 2 else j%2)=1 at vj
    change (if r+1=L then 2 else r%2)=2 at vr
    have lr : r=L-1 := by split at vr <;> omega
    rw [lr] at er
    split at vi <;> try contradiction
    split at vj <;> try contradiction
    have ai := interior z er i (by omega) ei
    have aj := interior z er j (by omega) ej
    by_cases ord : i ≤ j
    · exact short z i j ai.1 ord aj.2 (by omega) ei ej
    · exact short z j i aj.1 (by omega) ai.2 (by omega) ej ei
  refine ⟨S,odd_side odd f closed edges (fun i hi => by simp [S]; exact ⟨i,hi,rfl⟩),?_,base,proper,miss⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := loc ⟨v,hv⟩
  exact ⟨_,edges i hi⟩

/-- A shortest odd closed walk supplies the three-chromatic side. Each outside
    vertex misses a color of the walk, so deleting it costs at most two colors. -/
theorem triangle_free_split_three (G : FinGraph n) (k : Nat) (free : ¬ G.HasClique 3)
    (hchi : G.ChromaticAtLeast (k+4)) : G.IsTihanySplittable 3 (k+2) := by
  obtain ⟨S,lo,_,base,proper,miss⟩ := odd_palette G free (hchi 2 (by omega))
  refine ⟨S,lo,?_⟩
  intro c hc ⟨col,ok⟩
  have out : G.HasColoringOn (fun v => !S v) (k+1) :=
    ⟨fun x => (col x).castLE (by omega), fun x y e eq =>
      ok x y e (Fin.ext (congrArg (Fin.val (n := k+1)) eq))⟩
  exact hchi (3+k) (by omega) (reuse_palette base proper miss out)

/-- In a graph with no four-clique, a triangle is already a maximum
    clique. The shortest-walk argument covers graphs with no triangles. -/
theorem k4_free_split_three (G : FinGraph n) (k : Nat)
    (free : ¬ G.HasClique 4) (hchi : G.ChromaticAtLeast (k+4)) :
    G.IsTihanySplittable 3 (k+2) := by
  by_cases tri : G.HasClique 3
  · exact split_of_maximum_clique G 3 k (by simpa [Nat.add_comm,Nat.add_assoc,
      Nat.add_left_comm] using hchi) tri free
  · exact triangle_free_split_three G k tri hchi

theorem tihany_33 : Target_Tihany_33 := by
  intro n G h cap
  by_cases tri : G.HasClique 3
  · exact split_of_two_cliques 3 1 G h cap tri tri
  · exact triangle_free_split_three G 1 tri h

end Tihany.Solution
