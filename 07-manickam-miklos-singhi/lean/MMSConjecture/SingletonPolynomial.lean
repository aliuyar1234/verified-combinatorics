import MMSConjecture.Defs

namespace MMSConjecture

private def capacityPolynomial (k B C : Int) : Int :=
  let d := 544*k+320
  let v := 738*k+370
  let K := 1000*k
  let A := 33*d*C*(B+C)+23*v*B*(B-C)-33*K*C*B
  d*C*(33*k*d*C*(B+C)-33*d*C*B-10000*k*B*(B-C)-33*k*K*C*B) +
    k*v*(B-C)*A

-- Bernstein coefficients on each of sixteen subintervals of 0 ≤ C/B ≤ 1.
private theorem capacity_cell (i : Nat) (hi : i < 16) (x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ capacityPolynomial (x+4) (16*(y+z)) (((i:Int)+1)*y+i*z) := by
  have h0_0 := hz
  have h0_1 := Int.mul_nonneg h0_0 hz
  have h0_2 := Int.mul_nonneg h0_1 hz
  have c0_1 := Int.mul_nonneg h0_2 hx
  have c0_2 := Int.mul_nonneg c0_1 hx
  have c0_3 := Int.mul_nonneg c0_2 hx
  have h1_0 := hy
  have h1_1 := Int.mul_nonneg h1_0 hz
  have h1_2 := Int.mul_nonneg h1_1 hz
  have c1_1 := Int.mul_nonneg h1_2 hx
  have c1_2 := Int.mul_nonneg c1_1 hx
  have c1_3 := Int.mul_nonneg c1_2 hx
  have h2_0 := hy
  have h2_1 := Int.mul_nonneg h2_0 hy
  have h2_2 := Int.mul_nonneg h2_1 hz
  have c2_1 := Int.mul_nonneg h2_2 hx
  have c2_2 := Int.mul_nonneg c2_1 hx
  have c2_3 := Int.mul_nonneg c2_2 hx
  have h3_0 := hy
  have h3_1 := Int.mul_nonneg h3_0 hy
  have h3_2 := Int.mul_nonneg h3_1 hy
  have c3_1 := Int.mul_nonneg h3_2 hx
  have c3_2 := Int.mul_nonneg c3_1 hx
  have c3_3 := Int.mul_nonneg c3_2 hx
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold capacityPolynomial <;> grind only

private theorem capacity_positive (k B C : Int) (hk : 4 ≤ k) (hb : 0<B)
    (hc : 0≤C) (hcb : C≤B) : 0 ≤ capacityPolynomial k B C := by
  let i := min ((16*C)/B) 15
  have hd := Int.emod_add_mul_ediv (16*C) B
  have hm := Int.emod_lt_of_pos (16*C) hb
  have hl := Int.emod_nonneg (16*C) (by omega : B≠0)
  have hd' := Int.ediv_nonneg (show 0≤16*C by omega) (by omega : 0≤B)
  have hlow : 0 ≤ 16*C-i*B := by
    have hh := Int.mul_le_mul_of_nonneg_right (Int.min_le_left ((16*C)/B) 15) (by omega : 0≤B)
    dsimp [i]; grind only
  have hhigh : 0 ≤ (i+1)*B-16*C := by
    dsimp [i]; by_cases h : (16*C)/B ≤ 15
    · rw [Int.min_eq_left h]; grind only
    · rw [Int.min_eq_right (by omega)]; omega
  have hi : 0≤i ∧ i<16 := by dsimp [i]; omega
  have he : (i.toNat:Int)=i := by omega
  have h := capacity_cell i.toNat (by omega) (k-4) (16*C-i*B) ((i+1)*B-16*C) (by omega) hlow hhigh
  rw [he] at h
  unfold capacityPolynomial at *
  grind only

/-- Combine the two singleton capacity inequalities before bounding their common variable C. -/
theorem singleton_capacity_contradiction (k T D V F B C x a I J : Int)
    (hk : 4≤k) (hT : 0<T) (hB : 0<B) (hC : 0<C) (ha : 0≤a)
    (hsmallPos : 0≤B+C-a) (hbigPos : 0≤B+C-x) (hcb : C≤B)
    (hx : k*x≤B) (hd : (544*k+320)*T≤1000*k*D) (hv : (738*k+370)*T≤1000*k*V)
    (hf : 33*k*F≤10*V) (hVT : V≤T)
    (hIC : (V-k*F)*B≤I*C) (hJC : V*a-F*B≤J*C)
    (hs : D*(B+C-a)+I*(B-C)<T*B) (hj : D*(B+C-x)+J*(B-C)<T*B) : False := by
  let d := 544*k+320
  let v := 738*k+370
  let K := 1000*k
  have dpos : 0<d := by dsimp [d]; omega
  have vpos : 0<v := by dsimp [v]; omega
  have Kpos : 0<K := by dsimp [K]; omega
  have gap : 0≤B-C := by omega
  have id : 23*v*T*B ≤ 33*K*I*C := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hv (by omega : 0≤23*B)
    have h₂ := Int.mul_le_mul_of_nonneg_right hf (Int.mul_nonneg (by omega : 0≤K) (by omega : 0≤B))
    have h₃ := Int.mul_le_mul_of_nonneg_left hIC (by omega : 0≤33*K)
    dsimp [K,v] at *; grind only
  have jd : (33*v*a-10000*B)*T ≤ 33*K*J*C := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hv (by omega : 0≤33*a)
    have h₂ := Int.mul_le_mul_of_nonneg_right (show 33*k*F≤10*T by omega) (by omega : 0≤1000*B)
    have h₃ := Int.mul_le_mul_of_nonneg_left hJC (by omega : 0≤33*K)
    dsimp [K,v] at *; grind only
  let A := 33*d*C*(B+C)+23*v*B*(B-C)-33*K*C*B
  have small : A < 33*d*C*a := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hd (Int.mul_nonneg (by omega : 0≤33*C) hsmallPos)
    have h₂ := Int.mul_le_mul_of_nonneg_right id gap
    have h₃ := Int.mul_lt_mul_of_pos_left hs (Int.mul_pos (by omega : 0<33*K) hC)
    apply Int.lt_of_mul_lt_mul_left (a:=T) _ (by omega)
    dsimp [A,K,d] at *; grind only
  let Q := 33*k*d*C*(B+C)-33*d*C*B-10000*k*B*(B-C)-33*k*K*C*B
  have big : Q + 33*k*v*a*(B-C)<0 := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hd (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤33*k) (by omega : 0≤C)) hbigPos)
    have h₂ := Int.mul_le_mul_of_nonneg_right jd (Int.mul_nonneg (by omega : 0≤k) gap)
    have h₃ := Int.mul_lt_mul_of_pos_left hj (Int.mul_pos (Int.mul_pos (by omega : 0<33*k) Kpos) hC)
    have h₄ := Int.mul_le_mul_of_nonneg_right hx (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤33*d) (by omega : 0≤C)) (by omega : 0≤T))
    apply Int.lt_of_mul_lt_mul_left (a:=T) _ (by omega)
    dsimp [Q,K,d,v] at *; grind only
  have h₁ := Int.mul_neg_of_pos_of_neg (Int.mul_pos dpos hC) big
  have h₂ := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt small) (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤k) (by omega : 0≤v)) gap)
  have h := capacity_positive k B C hk hB (by omega) hcb
  unfold capacityPolynomial at h
  dsimp [A,Q,K,d,v] at *
  grind only

end MMSConjecture
