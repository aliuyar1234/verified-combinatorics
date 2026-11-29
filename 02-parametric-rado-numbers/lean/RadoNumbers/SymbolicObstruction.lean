import RadoNumbers.Defs

namespace RadoNumbers

/-- Sign of a nonzero power series at a positive infinitesimal argument. -/
private def LeadingPositive (f : Nat → Int) : Prop :=
  ∃ k, (∀ i, i < k → f i = 0) ∧ 0 < f k

private theorem leading_sign {f : Nat → Int} (hne : ∃ i, f i ≠ 0) :
    LeadingPositive f ∨ LeadingPositive (fun i => -f i) := by
  classical
  obtain ⟨i,hi⟩ := hne
  induction i using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ i, i < k ∧ f i ≠ 0
    · obtain ⟨i,hik,hi⟩ := earlier
      exact ih i hik hi
    have hz : ∀ i, i < k → f i = 0 := by
      intro i hik
      apply Classical.byContradiction
      exact fun h => earlier ⟨i,hik,h⟩
    by_cases hp : 0 < f k
    · exact Or.inl ⟨k,hz,hp⟩
    · exact Or.inr ⟨k,fun i h => by simp [hz i h],by dsimp; omega⟩

private theorem signs_exclusive {f : Nat → Int} (hp : LeadingPositive f)
    (hn : LeadingPositive (fun i => -f i)) : False := by
  obtain ⟨i,hiz,hip⟩ := hp
  obtain ⟨j,hjz,hjn⟩ := hn
  dsimp only at hjz hjn
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hjz i h
    omega
  · subst j
    omega
  · have := hiz j h
    omega

private theorem opposite_output {X Y Z : Nat → Int} {d m : Int} (hd : 0 < d)
    (hz : Z 0 = 0) (rec : ∀ i, d*Z (i+1) = m*Z i - (X i+Y i))
    (hx : LeadingPositive X) (hy : LeadingPositive Y) :
    LeadingPositive (fun i => -Z i) := by
  obtain ⟨j,hj,hjp⟩ := hx
  obtain ⟨k,hk,hkp⟩ := hy
  let l := min j k
  have before : ∀ i, i ≤ l → Z i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hz
    | succ i ih =>
      intro hi
      have hrec := rec i
      rw [ih (by omega),hj i (by dsimp [l] at hi; omega),hk i (by dsimp [l] at hi; omega)] at hrec
      simpa [Int.mul_eq_zero,show d ≠ 0 by omega] using hrec
  have hpositive : 0 < X l + Y l := by
    rcases Nat.lt_trichotomy j k with h | h | h
    · rw [show l = j by dsimp [l]; omega, hk j h]; omega
    · subst k; dsimp [l]; simp; omega
    · rw [show l = k by dsimp [l]; omega, hj k h]; omega
  have hrec := rec l
  rw [before l (by omega)] at hrec
  have hout : Z (l+1) < 0 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonneg (Int.le_of_lt hd) (show 0 ≤ Z (l+1) by omega)
    omega
  exact ⟨l+1,fun i hi => by simp [before i (by omega)],by dsimp; omega⟩

/-- Every identity graph for formal series satisfying
`-T*(X+Y)=(d-m*T)*Z` has a two-colouring, when all vertex series are
nonzero and d is positive. Taking a=-T and b=1-T covers b=a+1. -/
theorem affine_identity_graph_two_colorable {V : Type} (f : V → Nat → Int)
    (hne : ∀ v, ∃ i, f v i ≠ 0) {d m : Int} (hd : 0 < d) :
    ∃ color : V → Bool, ∀ x y z,
      f z 0 = 0 → (∀ i, d*f z (i+1) = m*f z i - (f x i + f y i)) →
      ¬ (color x = color y ∧ color y = color z) := by
  classical
  refine ⟨fun v => decide (LeadingPositive (f v)),?_⟩
  intro x y z hz rec ⟨hxy,hyz⟩
  by_cases hx : LeadingPositive (f x)
  · have hy : LeadingPositive (f y) := by simpa [hx,eq_comm] using hxy
    have hzp : LeadingPositive (f z) := by simpa [hy,eq_comm] using hyz
    exact signs_exclusive hzp (opposite_output hd hz rec hx hy)
  · have hy : ¬ LeadingPositive (f y) := by simpa [hx,eq_comm] using hxy
    have hzn : ¬ LeadingPositive (f z) := by simpa [hy,eq_comm] using hyz
    have hx' := (leading_sign (hne x)).resolve_left hx
    have hy' := (leading_sign (hne y)).resolve_left hy
    have h := opposite_output (X := fun i => -f x i) (Y := fun i => -f y i) (Z := fun i => - f z i) (m := m) hd
      (by simp [hz]) (fun i => by simp only [Int.mul_neg]; have := rec i; omega) hx' hy'
    exact hzn (by simpa using h)

end RadoNumbers
