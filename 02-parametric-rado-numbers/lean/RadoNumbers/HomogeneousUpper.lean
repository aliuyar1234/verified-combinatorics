import RadoNumbers.SymbolicCertificate

namespace RadoNumbers
open Symbolic

private def ceiling : Cubic := ⟨14,20,8,1⟩

private def edge (x y z : Nat) : Prop :=
  InRange ceiling (decode x) ∧ InRange ceiling (decode y) ∧ InRange ceiling (decode z) ∧
  Equation 1 1 1 (decode x) (decode y) (decode z)

private instance (x y z : Nat) : Decidable (edge x y z) := by unfold edge; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem core (col : Nat → Fin 3) :
    ∃ x y z, edge x y z ∧ col x = col y ∧ col y = col z := by
  apply Classical.byContradiction
  intro h
  have forbidden (x y z) (e : edge x y z) (hxy : col x = col y) (hyz : col y = col z) :
      False := h ⟨x,y,z,e,hxy,hyz⟩
  rado_refute_coloring col with forbidden using (include_str "Certificates/abb_homogeneous_1.json")

private def homogeneous (p : Cubic) (u b : Nat) : Nat :=
  p.c₀*b^3 + p.c₁*(u*b^2) + p.c₂*(u^2*b) + p.c₃*u^3

private theorem bounds {ceiling p : Cubic} (hp : InRange ceiling p) (u b : Nat) (hb : 1 ≤ b) :
    1 ≤ homogeneous p u b ∧ homogeneous p u b ≤ homogeneous ceiling u b := by
  obtain ⟨h,h0,h1,h2,h3⟩ := hp
  have hpos : 0 < b^3 := Nat.pow_pos (by omega)
  have hprod : 0 < p.c₀*b^3 := Nat.mul_pos h hpos
  unfold homogeneous
  exact ⟨by omega,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ h0) (Nat.mul_le_mul_right _ h1))
    (Nat.mul_le_mul_right _ h2)) (Nat.mul_le_mul_right _ h3)⟩

private theorem identity {d r c : Nat} {x y z : Cubic} (e : Equation d r c x y z) (u b : Nat) :
    (d*u+r*b)*homogeneous x u b + (c*b)*homogeneous y u b = (c*b)*homogeneous z u b := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := e
  have H0 := congrArg (b^4 * ·) h0
  have H1 := congrArg ((u*b^3) * ·) h1
  have H2 := congrArg ((u^2*b^2) * ·) h2
  have H3 := congrArg ((u^3*b) * ·) h3
  have H4 := congrArg (u^4 * ·) h4
  unfold homogeneous
  grind

/-- A two-parameter upper bound obtained by homogenizing a single forcing
graph. It has the conjectured leading term for each fixed b. -/
theorem abb_homogeneous_upper {a b : Nat} (hb : 1 ≤ b) (hab : b ≤ a) :
    RadoUpperBound3 a b b (a^3+5*a^2*b+7*a*b^2+b^3) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
  intro col
  obtain ⟨x,y,z,⟨hx,hy,hz,e⟩,hxy,hyz⟩ := core (fun i => col (homogeneous (decode i) u b))
  have hn : homogeneous ceiling u b = (b+u)^3+5*(b+u)^2*b+7*(b+u)*b^2+b^3 := by
    simp only [homogeneous,ceiling]; grind
  have range {p : Cubic} (hp : InRange ceiling p) := hn ▸ bounds hp u b hb
  have he := identity e u b
  simp only [Nat.one_mul,Nat.add_comm u b] at he
  exact ⟨_,_,_,(range hx).1,(range hx).2,(range hy).1,(range hy).2,(range hz).1,(range hz).2,
    he,hxy,hyz⟩

/-- Each sharp affine certificate also gives a two-dimensional upper bound.
The scale k and the numerator u of the rational parameter u/k are independent. -/
theorem abb_upper_of_homogenized_forces {d r c : Nat} (h : Forces d r c) (u k : Nat) (hk : 1 ≤ k) :
    let a := d*u+r*k
    RadoUpperBound3 a (c*k) (c*k) (a^3+k*a^2+(2*c+1)*k^2*a+k^3) := by
  dsimp only
  intro col
  obtain ⟨x,y,z,⟨hx,hy,hz,e⟩,hxy,hyz⟩ := h (fun i => col (homogeneous (decode i) u k))
  have hn : homogeneous (endpoint d r c) u k =
      (d*u+r*k)^3+k*(d*u+r*k)^2+(2*c+1)*k^2*(d*u+r*k)+k^3 := by
    simp only [homogeneous,endpoint]; grind
  have bound {p : Cubic} (hp : InRange (endpoint d r c) p) := hn ▸ bounds hp u k hk
  exact ⟨_,_,_,(bound hx).1,(bound hx).2,(bound hy).1,(bound hy).2,(bound hz).1,(bound hz).2,
    identity e u k,hxy,hyz⟩

end RadoNumbers
