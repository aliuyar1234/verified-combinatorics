import RadoNumbers.FiniteCertificate

namespace RadoNumbers.Symbolic

/-- A cubic with natural coefficients, stored constant term first. -/
structure Cubic where
  c₀ : Nat
  c₁ : Nat
  c₂ : Nat
  c₃ : Nat
  deriving DecidableEq

def Cubic.eval (p : Cubic) (t : Nat) : Nat :=
  p.c₀ + t*(p.c₁ + t*(p.c₂ + t*p.c₃))

private def radix : Nat := 16777216

/-- Packed labels are only an on-disk representation of the four coefficients. -/
def decode (n : Nat) : Cubic :=
  ⟨n % radix, n / radix % radix, n / radix^2 % radix, n / radix^3⟩

def endpoint (d r b : Nat) : Cubic :=
  ⟨r^3+r^2+(2*b+1)*r+1, d*(3*r^2+2*r+2*b+1), d^2*(3*r+1), d^3⟩

def InRange (n p : Cubic) : Prop :=
  1 ≤ p.c₀ ∧ p.c₀ ≤ n.c₀ ∧ p.c₁ ≤ n.c₁ ∧ p.c₂ ≤ n.c₂ ∧ p.c₃ ≤ n.c₃

instance (n p : Cubic) : Decidable (InRange n p) := by unfold InRange; infer_instance

private theorem eval_range {n p : Cubic} (h : InRange n p) (t : Nat) :
    1 ≤ p.eval t ∧ p.eval t ≤ n.eval t := by
  obtain ⟨hpos,h0,h1,h2,h3⟩ := h
  unfold Cubic.eval
  constructor
  · omega
  · exact Nat.add_le_add h0 (Nat.mul_le_mul_left t
      (Nat.add_le_add h1 (Nat.mul_le_mul_left t
        (Nat.add_le_add h2 (Nat.mul_le_mul_left t h3)))))

/-- Equality of all five coefficients in (dT+r)X+bY=bZ. -/
def Equation (d r b : Nat) (x y z : Cubic) : Prop :=
  r*x.c₀+b*y.c₀ = b*z.c₀ ∧
  r*x.c₁+d*x.c₀+b*y.c₁ = b*z.c₁ ∧
  r*x.c₂+d*x.c₁+b*y.c₂ = b*z.c₂ ∧
  r*x.c₃+d*x.c₂+b*y.c₃ = b*z.c₃ ∧
  d*x.c₃ = 0

instance (d r b : Nat) (x y z : Cubic) : Decidable (Equation d r b x y z) := by
  unfold Equation; infer_instance

private theorem eval_equation {d r b : Nat} {x y z : Cubic} (e : Equation d r b x y z) (t : Nat) :
    (d*t+r)*x.eval t+b*y.eval t = b*z.eval t := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := e
  have H1 := congrArg (t * ·) h1
  have H2 := congrArg (t^2 * ·) h2
  have H3 := congrArg (t^3 * ·) h3
  have H4 := congrArg (t^4 * ·) h4
  unfold Cubic.eval
  grind

def Valid (d r b x y z : Nat) : Prop :=
  InRange (endpoint d r b) (decode x) ∧ InRange (endpoint d r b) (decode y) ∧
  InRange (endpoint d r b) (decode z) ∧ Equation d r b (decode x) (decode y) (decode z)

instance (d r b x y z : Nat) : Decidable (Valid d r b x y z) := by unfold Valid; infer_instance

def Forces (d r b : Nat) : Prop :=
  ∀ col : Nat → Fin 3, ∃ x y z, Valid d r b x y z ∧ col x = col y ∧ col y = col z

theorem upper_of_forces {d r b : Nat} (h : Forces d r b) (t : Nat) :
    RadoUpperBound3 (d*t+r) b b ((d*t+r)^3+(d*t+r)^2+(2*b+1)*(d*t+r)+1) := by
  intro col
  obtain ⟨x,y,z,⟨hx,hy,hz,he⟩,hxy,hyz⟩ := h (fun i => col ((decode i).eval t))
  have hn : (endpoint d r b).eval t = (d*t+r)^3+(d*t+r)^2+(2*b+1)*(d*t+r)+1 := by
    simp only [endpoint, Cubic.eval]; grind
  have bounds {v : Nat} (hv : InRange (endpoint d r b) (decode v)) := hn ▸ eval_range hv t
  exact ⟨_,_,_,(bounds hx).1,(bounds hx).2,(bounds hy).1,(bounds hy).2,
    (bounds hz).1,(bounds hz).2,eval_equation he t,hxy,hyz⟩

macro "symbolic_abb " file:str : tactic =>
  `(tactic| (
    intro col
    apply Classical.byContradiction
    intro h
    have forbidden (x y z) (e : Valid _ _ _ x y z) (hxy : col x = col y)
        (hyz : col y = col z) : False := h ⟨x,y,z,e,hxy,hyz⟩
    rado_refute_coloring col with forbidden using (include_str $file)))

end RadoNumbers.Symbolic
