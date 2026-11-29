import RadoNumbers.Defs

namespace RadoNumbers

/-- These five points force a solution as soon as they use at most two colors.
The scale q is arbitrary. -/
theorem abb_solution_of_two_colors_on_five_points {a b q : Nat}
    (hb : 1≤b) (ha : b≤a) (hq : 1≤q) (col : Nat → Fin 3) (c d : Fin 3)
    (colors : ∀ n ∈ [q*b^2,q*(a*b+b^2),q*(a*b+2*b^2),q*(a+b)^2,q*(a^2+3*a*b+b^2)],
      col n=c ∨ col n=d) : HasMonoSol3 a b b (q*(a^2+3*a*b+b^2)) col := by
  let A := q*b^2
  let B := q*(a*b+b^2)
  let C := q*(a*b+2*b^2)
  let D := q*(a+b)^2
  let E := q*(a^2+3*a*b+b^2)
  have pos : 1≤A := Nat.mul_pos hq (Nat.pow_pos hb)
  have hAB : A≤B := by dsimp [A,B]; exact Nat.mul_le_mul_left _ (by omega)
  have hBC : B≤C := by dsimp [B,C]; exact Nat.mul_le_mul_left _ (by omega)
  have hCD : C≤D := by
    have h := Nat.mul_self_le_mul_self ha
    dsimp [C,D]; apply Nat.mul_le_mul_left; grind
  have hDE : D≤E := by dsimp [D,E]; apply Nat.mul_le_mul_left; grind
  have ca : col A=c ∨ col A=d := colors A (by simp [A])
  have cb : col B=c ∨ col B=d := colors B (by simp [B])
  have cc : col C=c ∨ col C=d := colors C (by simp [C])
  have cd : col D=c ∨ col D=d := colors D (by simp [D])
  have ce : col E=c ∨ col E=d := colors E (by simp [E])
  apply Classical.byContradiction
  intro hno
  have forbid {x y z : Nat} (hx : 1≤x ∧ x≤E) (hy : 1≤y ∧ y≤E) (hz : 1≤z ∧ z≤E)
      (e : a*x+b*y=b*z) : ¬ (col x=col y ∧ col y=col z) :=
    fun h => hno ⟨x,y,z,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,e,h.1,h.2⟩
  have rA : 1≤A ∧ A≤E := by omega
  have rB : 1≤B ∧ B≤E := by omega
  have rC : 1≤C ∧ C≤E := by omega
  have rD : 1≤D ∧ D≤E := by omega
  have rE : 1≤E ∧ E≤E := by omega
  have ab := forbid rA rA rB (by dsimp [A,B]; grind)
  have bd := forbid rB rB rD (by dsimp [B,D]; grind)
  have ade := forbid rA rD rE (by dsimp [A,D,E]; grind)
  have cad := forbid rC rA rD (by dsimp [C,A,D]; grind)
  have cbe := forbid rC rB rE (by dsimp [C,B,E]; grind)
  grind

end RadoNumbers
