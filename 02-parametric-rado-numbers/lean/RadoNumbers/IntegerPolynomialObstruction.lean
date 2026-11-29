import RadoNumbers.Defs

namespace RadoNumbers.PolynomialObstruction

/-- Integer coefficients, in increasing order of exponent. -/
structure Polynomial where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int

def Polynomial.eval (p : Polynomial) (a : Int) : Int :=
  p.c₀ + a*(p.c₁ + a*(p.c₂ + a*p.c₃))

private def Div (k : Int) (p : Polynomial) : Prop :=
  k ∣ p.c₀ ∧ k ∣ p.c₁ ∧ k ∣ p.c₂ ∧ k ∣ p.c₃

private theorem dvd_eval {k : Int} {p : Polynomial} (h : Div k p) (a : Int) : k ∣ p.eval a := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,⟨s,hs⟩⟩ := h
  exact ⟨u+a*(v+a*(w+a*s)),by unfold Polynomial.eval; grind⟩

/-- Coefficient identities of TX+bY=bZ for a nonzero constant b. -/
def Edge (b : Int) (x y z : Polynomial) : Prop :=
  z.c₀=y.c₀ ∧ x.c₀=b*(z.c₁-y.c₁) ∧ x.c₁=b*(z.c₂-y.c₂) ∧
  x.c₂=b*(z.c₃-y.c₃) ∧ x.c₃=0

private def gap (y z : Polynomial) : Polynomial := ⟨z.c₁-y.c₁,z.c₂-y.c₂,z.c₃-y.c₃,0⟩

private theorem factor {b : Int} {x y z : Polynomial} (e : Edge b x y z) (a : Int) :
    x.eval a = b*(gap y z).eval a ∧ z.eval a = y.eval a+a*(gap y z).eval a := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := e
  simp only [Polynomial.eval, gap]
  grind

private theorem anchor {b : Int} {x y z : Polynomial} (e : Edge b x y z) : Div b x := by
  obtain ⟨_,h1,h2,h3,h4⟩ := e
  exact ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,⟨0,by grind⟩⟩

private theorem square_anchor {b : Int} {x y z : Polynomial} (hb : 0 < b) (e : Edge b x y z) :
    Div (b*b) x ↔ Div b (gap y z) := by
  obtain ⟨_,e1,e2,e3,e4⟩ := e
  have cancel (v w : Int) (h : v=b*w) : b*b ∣ v ↔ b ∣ w := by
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q,Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) (by grind)⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,by grind⟩
  simp only [Div,gap,e4,Int.dvd_zero,and_true]
  exact and_congr (cancel _ _ e1) (and_congr (cancel _ _ e2) (cancel _ _ e3))

private theorem gap_div {k : Int} {y z : Polynomial} (hy : Div k y) (hz : Div k z) :
    Div k (gap y z) :=
  ⟨Int.dvd_sub hz.2.1 hy.2.1, Int.dvd_sub hz.2.2.1 hy.2.2.1,
    Int.dvd_sub hz.2.2.2 hy.2.2.2, Int.dvd_zero k⟩

private theorem back_div {k b : Int} {x y z : Polynomial} (e : Edge b x y z)
    (hu : Div k (gap y z)) (hz : Div k z) : Div k y := by
  have back {v w : Int} (h : k ∣ v-w) (hv : k ∣ v) : k ∣ w :=
    (show v-(v-w)=w by omega) ▸ Int.dvd_sub hv h
  exact ⟨e.1 ▸ hz.1,back hu.1 hz.2.1,back hu.2.1 hz.2.2.1,back hu.2.2.1 hz.2.2.2⟩

private theorem from_square {b : Int} {p : Polynomial} (h : Div (b*b) p) : Div b p := by
  have sub {v : Int} : b*b ∣ v → b ∣ v := Int.dvd_trans ⟨b,rfl⟩
  exact ⟨sub h.1,sub h.2.1,sub h.2.2.1,sub h.2.2.2⟩

/-- The interval coloring only needs these divisibility consequences on each edge.
A common divisor at the test value excludes the sharp endpoint from a blue edge. -/
theorem graph_three_colorable_of_divisibility {V : Type} (value : V → Int)
    (single square : V → Prop) (edgeRel : V → V → V → Prop) (a b d : Int)
    (hb : 2 ≤ b) (ha : 2*b ≤ a) (hd : 2 ≤ d) (hdb : d ∣ b) (hda : d ∣ a)
    (bounds : ∀ v, 1 ≤ value v ∧ value v ≤ a^3+a^2+(2*b+1)*a+1)
    (divValue : ∀ v, single v → b ∣ value v) (subSquare : ∀ v, square v → single v)
    (facts : ∀ i j k, edgeRel i j k → ∃ u : Int, value i=b*u ∧ value k=value j+a*u ∧
      single i ∧ (square i → b ∣ u) ∧ (square i → single k → single j) ∧
      (single j → single k → square i ∧ b ∣ u) ∧ (square j → square k → b*b ∣ u)) :
    ∃ col : V → Fin 3, ∀ i j k, edgeRel i j k → ¬ (col i=col j ∧ col j=col k) := by
  classical
  let C := b*a
  let D := b*C
  let E := b*(a*a+a)
  let F := a*(a*a+a+b+1)
  let N := F+C+1
  let red (v : V) := value v ≠ N ∧
    (F < value v ∨ (value v ≤ C ∧ ¬ single v) ∨
      (value v ≤ D ∧ square v))
  let blue (v : V) := value v=N ∨ (value v≤E ∧ single v)
  let col (v : V) : Fin 3 := if red v then 1 else if blue v then 2 else 0
  have hr (v) : col v=1 ↔ red v := by by_cases h : red v <;> by_cases h' : blue v <;> simp [col,h,h']
  have hs (v) : col v=2 ↔ ¬ red v ∧ blue v := by by_cases h : red v <;> by_cases h' : blue v <;> simp [col,h,h']
  have hg (v) : col v=0 ↔ ¬ red v ∧ ¬ blue v := by by_cases h : red v <;> by_cases h' : blue v <;> simp [col,h,h']
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have eqN : a^3+a^2+(2*b+1)*a+1=N := by dsimp [N,F,C]; grind
  have range (v) := eqN ▸ bounds v
  have apos : 0≤a*a := Int.mul_nonneg (by omega) (by omega)
  have cpos : 0<C := Int.mul_pos bp ap
  have cd : C≤D := by
    have := Int.mul_nonneg (by omega : 0≤b-1) (by omega : 0≤C)
    dsimp [D]; grind
  have ce : C≤E := by
    have := Int.mul_nonneg (by omega : 0≤b) apos
    dsimp [C,E]; grind
  have cf : C<F := by
    have := Int.mul_pos ap (by omega : 0<a*a+a+1)
    dsimp [C,F]; grind
  have mid : a*C+D ≤ F := by
    have h1 := Int.mul_nonneg (show 0≤a-2*b by omega) (show 0≤a by omega)
    have h2 := Int.mul_nonneg (show 0≤a-b by omega) (show 0≤b by omega)
    have h3 := Int.mul_nonneg (show 0≤a by omega) (show 0≤a*a-b*a-b*b by grind)
    have h4 := Int.mul_nonneg (show 0≤a by omega) (show 0≤a+b+1 by omega)
    dsimp [C,D,F]; grind
  have nmod : ¬ d ∣ N := by
    obtain ⟨q,hq⟩ := hda
    intro hd
    have h : d ∣ N-1 := ⟨q*(a*a+a+b+1+b),by dsimp [N,F,C]; grind⟩
    have one := Int.dvd_sub hd h
    rw [show N-(N-1)=1 by omega] at one
    have := Int.le_of_dvd (show (0:Int)<1 by decide) one
    omega
  refine ⟨col,?_⟩
  rintro i j k edge ⟨hij,hjk⟩
  obtain ⟨u,hx,hz,dx,sqDiv,backDiv,bothDiv,bothSq⟩ := facts i j k edge
  have xi := range i
  have yj := range j
  have zk := range k
  have up : 0<u := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤ -u by omega)
    grind
  have hdouble := Int.mul_nonneg (show 0≤a-2*b by omega) (show 0≤u by omega)
  have xf : value i ≤ F := by dsimp [N] at zk; grind
  have yn : value j ≠ N := by have := Int.mul_pos ap up; omega
  have xn : value i ≠ N := by dsimp [N]; omega
  by_cases xr : red i
  · have yr := (hr j).mp (hij.symm.trans ((hr i).mpr xr))
    have zr := (hr k).mp (hjk.symm.trans ((hr j).mpr yr))
    obtain ⟨xd,xsq⟩ : value i ≤ D ∧ square i := by
      rcases xr.2 with h | h | h
      · omega
      · exact False.elim (h.2 dx)
      · exact h
    have du := sqDiv xsq
    have ub : b ≤ u := Int.le_of_dvd up du
    have shift := Int.mul_nonneg (show 0≤u-b by omega) (show 0≤a by omega)
    have zn := zr.1
    have yf : value j ≤ F := by dsimp [N,C] at *; grind
    have yd : value j ≤ D := by
      rcases yr.2 with h | h | h <;> omega
    have uc : u ≤ C := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_pos bp (show 0<u-C by omega)
      dsimp [D] at xd; grind
    have lim := Int.mul_nonneg (show 0≤C-u by omega) (show 0≤a by omega)
    have zf : value k ≤ F := by grind
    have zc : C < value k := by dsimp [C]; grind
    obtain ⟨zd,zsq⟩ : value k ≤ D ∧ square k := by
      rcases zr.2 with h | h | h <;> first | exact h | omega
    have dy := backDiv xsq (subSquare k zsq)
    have ysq : square j := by
      rcases yr.2 with h | h | h
      · omega
      · exact False.elim (h.2 dy)
      · exact h.2
    have usq : b*b ≤ u := Int.le_of_dvd up (bothSq ysq zsq)
    have := Int.mul_nonneg (show 0≤u-b*b by omega) (show 0≤a by omega)
    dsimp [D,C] at zd; grind
  by_cases xb : blue i
  · have xc := (hs i).mpr ⟨xr,xb⟩
    have yb := (hs j).mp (hij.symm.trans xc)
    have zb := (hs k).mp (hjk.symm.trans (hij.symm.trans xc))
    obtain ⟨_,dy⟩ := yb.2.resolve_left yn
    have zdvd : d ∣ value k := by
      have hmul : d ∣ a*u := Int.dvd_mul_of_dvd_left hda
      rw [hz]; exact Int.dvd_add (Int.dvd_trans hdb (divValue j dy)) hmul
    have zn : value k ≠ N := fun h => nmod (h ▸ zdvd)
    obtain ⟨ze,dz⟩ := zb.2.resolve_left zn
    obtain ⟨xsq,du⟩ := bothDiv dy dz
    have xd : D < value i := by
      apply Classical.byContradiction
      intro h
      exact xr ⟨xn,Or.inr (Or.inr ⟨by omega,xsq⟩)⟩
    obtain ⟨w,hw⟩ := du
    change u=b*w at hw
    rw [hx,hw] at xd
    rw [hw] at hz
    have aw : a<w := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤b) (by omega : 0≤b)) (show 0≤a-w by omega)
      dsimp [D,C] at xd; grind
    have lhs := Int.mul_nonneg (show 0≤w-a-1 by omega) (Int.mul_nonneg (by omega : 0≤a) (by omega : 0≤b))
    dsimp [E] at ze; grind
  · have xc := (hg i).mpr ⟨xr,xb⟩
    have yg := (hg j).mp (hij.symm.trans xc)
    have zg := (hg k).mp (hjk.symm.trans (hij.symm.trans xc))
    have xe : E < value i := by
      apply Classical.byContradiction
      intro h; exact xb (Or.inr ⟨by omega,dx⟩)
    have yc : C < value j := by
      apply Classical.byContradiction
      intro h
      by_cases dy : single j
      · exact yg.2 (Or.inr ⟨by omega,dy⟩)
      · exact yg.1 ⟨yn,Or.inr (Or.inl ⟨by omega,dy⟩)⟩
    have uu : a*a+a < u := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_nonneg (show 0≤b by omega) (show 0≤a*a+a-u by omega)
      dsimp [E] at xe; grind
    have shift := Int.mul_nonneg (show 0≤a by omega) (show 0≤u-a*a-a-1 by omega)
    have zn : value k ≠ N := fun h => zg.2 (Or.inl h)
    apply zg.1
    refine ⟨zn,Or.inl ?_⟩
    dsimp [C] at yc; dsimp [F]; grind

/-- Every identity graph of integer cubics within the sharp bound at a multiple
of b (at least 2b) admits three colors. Numeric collisions are allowed.
The parameter used to color the abstract graph need not be admissible in the
conjecture. This applies to the unshifted ring Z[T]. -/
theorem integer_cubic_graph_three_colorable {V : Type} (p : V → Polynomial)
    (a b : Int) (hb : 2 ≤ b) (ha : 2*b ≤ a) (hm : b ∣ a)
    (bounds : ∀ v, 1 ≤ (p v).eval a ∧ (p v).eval a ≤ a^3+a^2+(2*b+1)*a+1) :
    ∃ col : V → Fin 3, ∀ i j k, Edge b (p i) (p j) (p k) →
      ¬ (col i=col j ∧ col j=col k) := by
  apply graph_three_colorable_of_divisibility (fun v => (p v).eval a)
    (fun v => Div b (p v)) (fun v => Div (b*b) (p v))
    (fun i j k => Edge b (p i) (p j) (p k)) a b b hb ha hb (Int.dvd_refl _) hm bounds
    (fun _ h => dvd_eval h a) (fun _ h => from_square h)
  intro i j k e
  obtain ⟨hx,hz⟩ := factor e a
  have sq := square_anchor (by omega) e
  exact ⟨_,hx,hz,anchor e,fun h => dvd_eval (sq.mp h) a,
    fun h hz => back_div e (sq.mp h) hz,
    fun hy hz => ⟨sq.mpr (gap_div hy hz),dvd_eval (gap_div hy hz) a⟩,
    fun hy hz => dvd_eval (gap_div hy hz) a⟩

private def horner : List Int → Int → Int
  | [], _ => 0
  | c::cs, t => c+t*horner cs t

private theorem stable_sign (cs : List Int) :
    ∃ m : Int, (∀ t, m≤t → horner cs t=0) ∨
      (∀ t, m≤t → 0<horner cs t) ∨ (∀ t, m≤t → horner cs t<0) := by
  induction cs with
  | nil => exact ⟨0,Or.inl (fun _ _ => rfl)⟩
  | cons c cs ih =>
    obtain ⟨m,h | h | h⟩ := ih
    · refine ⟨m,?_⟩
      rcases Int.lt_trichotomy c 0 with hc | hc | hc
      · exact Or.inr (Or.inr (fun t ht => by simp [horner,h t ht,hc]))
      · exact Or.inl (fun t ht => by simp [horner,h t ht,hc])
      · exact Or.inr (Or.inl (fun t ht => by simp [horner,h t ht,hc]))
    · refine ⟨max m (max 1 (1-c)),Or.inr (Or.inl ?_)⟩
      intro t ht
      have hh := h t (by omega)
      have := Int.mul_nonneg (show 0≤t by omega) (show 0≤horner cs t-1 by omega)
      simp only [horner]; grind
    · refine ⟨max m (max 1 (1+c)),Or.inr (Or.inr ?_)⟩
      intro t ht
      have hh := h t (by omega)
      have := Int.mul_nonneg (show 0≤t by omega) (show 0≤ -horner cs t-1 by omega)
      simp only [horner]; grind

private theorem eventually_nonnegative (cs : List Int)
    (h : ∀ m : Int, ∃ t, m≤t ∧ 0≤horner cs t) : ∃ m, ∀ t, m≤t → 0≤horner cs t := by
  obtain ⟨m,hz | hp | hn⟩ := stable_sign cs
  · exact ⟨m,fun t ht => by rw [hz t ht]; decide⟩
  · exact ⟨m,fun t ht => Int.le_of_lt (hp t ht)⟩
  · obtain ⟨t,ht,hpos⟩ := h m
    have := hn t ht
    omega

private theorem finite_bound {n : Nat} (f : Fin n → Int) : ∃ t, ∀ i, f i ≤ t := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (fun i => f i.succ)
    refine ⟨max t (f 0), Fin.cases (by omega) ?_⟩
    intro i
    have := ht i
    omega

/-- Polynomial bounds attained cofinally become simultaneous eventual bounds on any finite list. -/
theorem eventually_cubic_bounds {n : Nat} (p : Fin n → Polynomial) (cap : Polynomial)
    (cofinal : ∀ i (m : Int), ∃ t, m≤t ∧ 1≤(p i).eval t ∧ (p i).eval t≤cap.eval t) :
    ∃ m : Int, ∀ i t, m≤t → 1≤(p i).eval t ∧ (p i).eval t≤cap.eval t := by
  classical
  have eventually (i : Fin n) : ∃ m : Int, ∀ t, m≤t →
      1≤(p i).eval t ∧ (p i).eval t≤cap.eval t := by
    let q := p i
    let lo := [q.c₀-1,q.c₁,q.c₂,q.c₃]
    let hi := [cap.c₀-q.c₀,cap.c₁-q.c₁,cap.c₂-q.c₂,cap.c₃-q.c₃]
    have low (t) : horner lo t=(p i).eval t-1 := by
      simp only [horner,lo,q,Polynomial.eval]; grind
    have high (t) : horner hi t=cap.eval t-(p i).eval t := by
      simp only [horner,hi,q,Polynomial.eval]; grind
    obtain ⟨l,hl⟩ := eventually_nonnegative lo (fun m => by
      obtain ⟨t,ht,hlo,_⟩ := cofinal i m
      exact ⟨t,ht,by rw [low]; omega⟩)
    obtain ⟨u,hu⟩ := eventually_nonnegative hi (fun m => by
      obtain ⟨t,ht,_,hhi⟩ := cofinal i m
      exact ⟨t,ht,by rw [high]; omega⟩)
    refine ⟨max l u,fun t ht => ?_⟩
    have h1 := hl t (by omega)
    have h2 := hu t (by omega)
    rw [low] at h1; rw [high] at h2
    omega
  let cutoff i := Classical.choose (eventually i)
  obtain ⟨m,hm⟩ := finite_bound cutoff
  exact ⟨m,fun i t ht => Classical.choose_spec (eventually i) t (Int.le_trans (hm i) ht)⟩

/-- A cofinal set of in-range specializations for each polynomial suffices.
In particular, even if the bounds are required only at coprime parameters,
no finite fixed integer-cubic identity graph forces the exact upper bound
on an unbounded slice with constant b ≥ 2. -/
theorem cofinal_integer_cubic_graph_three_colorable {n : Nat} (p : Fin n → Polynomial)
    (b : Int) (hb : 2 ≤ b)
    (cofinal : ∀ i (m : Int), ∃ t, m≤t ∧ 1≤(p i).eval t ∧
      (p i).eval t≤t^3+t^2+(2*b+1)*t+1) :
    ∃ col : Fin n → Fin 3, ∀ i j k, Edge b (p i) (p j) (p k) →
      ¬ (col i=col j ∧ col j=col k) := by
  let cap : Polynomial := ⟨1,2*b+1,1,1⟩
  have capEq (t : Int) : cap.eval t=t^3+t^2+(2*b+1)*t+1 := by
    simp only [cap,Polynomial.eval]; grind
  obtain ⟨m,hm⟩ := eventually_cubic_bounds p cap (by simpa only [capEq] using cofinal)
  let q := max 2 m
  have hq : 2≤q := by dsimp [q]; omega
  have hq' : m≤q := by dsimp [q]; omega
  have h1 := Int.mul_nonneg (show 0≤b-1 by omega) (show 0≤q by omega)
  have h2 := Int.mul_nonneg (show 0≤b by omega) (show 0≤q-2 by omega)
  apply integer_cubic_graph_three_colorable p (b*q) b hb (by grind) ⟨q,rfl⟩
  intro i
  simpa only [capEq] using hm i (b*q) (by grind)

end RadoNumbers.PolynomialObstruction
