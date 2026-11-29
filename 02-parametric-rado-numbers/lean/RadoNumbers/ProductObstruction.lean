import RadoNumbers.IntegerPolynomialObstruction

namespace RadoNumbers.ProductObstruction
open PolynomialObstruction

/-- Coefficient identities for (tB+r)X+B Y=B Z in the variable B when r ≠ 0. -/
def Edge (t r : Int) (x y z : Polynomial) : Prop :=
  x.c₀=0 ∧ z.c₀=y.c₀+t*x.c₀+r*x.c₁ ∧ z.c₁=y.c₁+t*x.c₁+r*x.c₂ ∧
  z.c₂=y.c₂+t*x.c₂+r*x.c₃ ∧ z.c₃=y.c₃+t*x.c₃

private def gap (x : Polynomial) : Polynomial := ⟨x.c₁,x.c₂,x.c₃,0⟩

/-- At any common-divisor test value, all cubic identities at the sharp endpoint
have an avoiding coloring. Vertices may coincide at evaluation. -/
theorem product_cubic_graph_three_colorable {V : Type} (p : V → Polynomial)
    (t r b d : Int) (hr : r ≠ 0) (hd : 2 ≤ d) (hb : 2 ≤ b) (ha : 2*b ≤ t*b+r)
    (hdb : d ∣ b) (hdr : d ∣ r)
    (bounds : ∀ v, 1 ≤ (p v).eval b ∧ (p v).eval b ≤ (t*b+r)^3+(t*b+r)^2+(2*b+1)*(t*b+r)+1) :
    ∃ col : V → Fin 3, ∀ i j k, Edge t r (p i) (p j) (p k) →
      ¬ (col i=col j ∧ col j=col k) := by
  apply graph_three_colorable_of_divisibility (fun i => (p i).eval b)
    (fun i => (p i).c₀=0) (fun i => (p i).c₀=0 ∧ (p i).c₁=0)
    (fun i j k => Edge t r (p i) (p j) (p k)) (t*b+r) b d hb ha hd hdb
    (Int.dvd_add (Int.dvd_mul_of_dvd_right hdb) hdr) bounds
    (fun i h => ⟨(p i).c₁+b*((p i).c₂+b*(p i).c₃),by simp [Polynomial.eval,h]⟩) (fun _ h => h.1)
  intro i j k e
  let x := p i
  let y := p j
  let z := p k
  obtain ⟨e0,e1,e2,e3,e4⟩ : Edge t r x y z := e
  have dgap (h : x.c₁=0) : b ∣ (gap x).eval b :=
    ⟨x.c₂+b*x.c₃,by simp [Polynomial.eval,gap,h]⟩
  have cancel {v : Int} (h : r*v=0) : v=0 := (Int.mul_eq_zero.mp h).resolve_left hr
  have one (hy : y.c₀=0) (hz : z.c₀=0) : x.c₁=0 := cancel (by grind)
  refine ⟨(gap x).eval b,?_,?_,e0,fun h => dgap h.2,?_,?_,?_⟩
  · change x.eval b=_
    simp only [Polynomial.eval,gap,e0]; grind
  · change z.eval b=y.eval b+_
    simp only [Polynomial.eval,gap]; grind
  · intro h hz
    change y.c₀=0
    have hx : x.c₁=0 := h.2
    change z.c₀=0 at hz
    grind
  · intro hy hz
    exact ⟨⟨e0,one hy hz⟩,dgap (one hy hz)⟩
  · intro hy hz
    have h1 := one hy.1 hz.1
    obtain ⟨_,hy1⟩ : y.c₀=0 ∧ y.c₁=0 := hy
    obtain ⟨_,hz1⟩ : z.c₀=0 ∧ z.c₁=0 := hz
    have h2 : x.c₂=0 := cancel (by grind)
    exact ⟨x.c₃,by simp only [Polynomial.eval,gap,h1,h2]; grind⟩

/-- With a nonunit offset, bounds only on an unbounded subsequence already
suffice. In particular, restricting that subsequence to coprime b does not
rescue a fixed integer-polynomial identity graph. -/
theorem cofinal_product_cubic_graph_three_colorable {n : Nat} (p : Fin n → Polynomial)
    (t r d : Int) (ht : 2 ≤ t) (hs : 0 ≤ r ∨ 3 ≤ t) (hr : r ≠ 0)
    (hd : 2 ≤ d) (hdr : d ∣ r)
    (cofinal : ∀ i (m : Int), ∃ b, m≤b ∧ 1≤(p i).eval b ∧
      (p i).eval b≤(t*b+r)^3+(t*b+r)^2+(2*b+1)*(t*b+r)+1) :
    ∃ col : Fin n → Fin 3, ∀ i j k, Edge t r (p i) (p j) (p k) →
      ¬ (col i=col j ∧ col j=col k) := by
  let cap : Polynomial := ⟨r^3+r^2+r+1,3*t*r^2+2*t*r+t+2*r,3*t^2*r+t^2+2*t,t^3⟩
  have capEq (b) : cap.eval b=(t*b+r)^3+(t*b+r)^2+(2*b+1)*(t*b+r)+1 := by
    simp only [cap,Polynomial.eval]; grind
  obtain ⟨m,hm⟩ := eventually_cubic_bounds p cap (by simpa only [capEq] using cofinal)
  let q := max 2 (max m (-r))
  have hq : 2≤q ∧ m≤q ∧ -r≤q := by dsimp [q]; omega
  have h := Int.mul_nonneg (show 0≤d-1 by omega) (show 0≤q by omega)
  have hb : q≤d*q := by grind
  have ha : 2*(d*q)≤t*(d*q)+r := by
    rcases hs with h | h
    · have := Int.mul_nonneg (show 0≤t-2 by omega) (show 0≤d*q by omega)
      grind
    · have := Int.mul_nonneg (show 0≤t-3 by omega) (show 0≤d*q by omega)
      grind
  apply product_cubic_graph_three_colorable p t r (d*q) d hr hd (by omega) ha ⟨q,rfl⟩ hdr
  intro i
  simpa only [capEq] using hm i (d*q) (by omega)

/-- A single graph of identities cannot force the sharp endpoint on the genuine
two-parameter family a=bt+r with a fixed r≥2. The label coefficients may even
depend arbitrarily on t. The range is only assumed at coprime specializations. -/
theorem uniform_nonunit_offset_graph_three_colorable {n : Nat}
    (p : Fin n → Nat → Polynomial) (r tmin bmin : Nat) (hr : 2≤r)
    (bounds : ∀ (i : Fin n) (t b : Nat), tmin≤t → bmin≤b → Nat.gcd b r=1 →
      1≤(p i t).eval (b : Int) ∧ (p i t).eval (b : Int)≤
        ((t:Int)*b+r)^3+((t:Int)*b+r)^2+(2*(b:Int)+1)*((t:Int)*b+r)+1) :
    ∃ col : Fin n → Fin 3, ∀ i j k,
      (∀ t : Nat, tmin≤t → Edge t r (p i t) (p j t) (p k t)) →
      ¬ (col i=col j ∧ col j=col k) := by
  let t := max tmin 2
  have ht : tmin≤t ∧ 2≤t := by dsimp [t]; omega
  have co (i : Fin n) (m : Int) : ∃ b : Int, m≤b ∧ 1≤(p i t).eval b ∧
      (p i t).eval b≤((t:Int)*b+r)^3+((t:Int)*b+r)^2+(2*b+1)*((t:Int)*b+r)+1 := by
    let q := m.toNat+bmin+1
    let b := r*q+1
    have big := Nat.mul_le_mul_right q (show 1≤r by omega)
    have bm : bmin≤b := by dsimp [b,q] at *; omega
    have mn : m.toNat≤b := by dsimp [b,q] at *; omega
    have mi : m≤(b:Int) := by omega
    have rem : b%r=1 := by simp [b,Nat.add_mod,Nat.mod_eq_of_lt (show 1<r by omega)]
    have cop : Nat.gcd b r=1 := by rw [Nat.gcd_comm,Nat.gcd_rec,rem]; simp
    exact ⟨b,mi,bounds i t b ht.1 bm cop⟩
  obtain ⟨col,h⟩ := cofinal_product_cubic_graph_three_colorable (fun i => p i t)
    t r r (by omega) (Or.inl (by omega)) (by omega) (by omega) (Int.dvd_refl _) co
  exact ⟨col,fun i j k e => h i j k (e t ht.1)⟩

end RadoNumbers.ProductObstruction
