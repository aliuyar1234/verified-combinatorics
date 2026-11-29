import AharoniBerger.Path
import Init.Data.Nat.Sqrt.Lemmas

namespace AharoniBerger.Solution

private theorem emptyRainbow (F : MatchingFamily C m L R) : F.HasPartialRainbow 0 :=
  ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0⟩

/-- A rectangular family has a rainbow of size k+1 whenever the last
augmentation satisfies the product inequality. -/
theorem partial_product (F : MatchingFamily C m L R) (hk : k < m)
    (hp : k < (m-k)*(C-k)) : F.HasPartialRainbow (k+1) := by
  have iterate (j : Nat) (hj : j ≤ k+1) : F.HasPartialRainbow j := by
    induction j with
    | zero => exact emptyRainbow F
    | succ j ih =>
      have hh : j ≤ k := by omega
      have prod : (m-k)*(C-k) ≤ (m-j)*(C-j) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact Drisko.augment_product (by omega) (by omega) (ih (by omega))
  exact iterate _ (Nat.le_refl _)

/-- The Barát–Gyárfás–Sárközy bound, written with integer division. -/
theorem bgs_rectangular (F : MatchingFamily C n L R) (d : Nat)
    (hc : n + n/(d+1) ≤ C+d+1) : F.HasPartialRainbow (n-d) := by
  by_cases h : n ≤ d
  · simpa [Nat.sub_eq_zero_of_le h] using emptyRainbow F
  let k := n-d-1
  have pred : n-d = k+1 := by dsimp [k]; omega
  have diff : n-k = d+1 := by dsimp [k]; omega
  rw [pred]
  apply partial_product F (by dsimp [k]; omega)
  rw [diff]
  have width : n/(d+1) ≤ C-k := by dsimp [k]; omega
  have floor := Nat.mod_add_div n (d+1)
  have rem := Nat.mod_lt n (show 0 < d+1 by omega)
  have bound := Nat.mul_le_mul_left (d+1) width
  have hk : k+d+1 = n := by dsimp [k]; omega
  omega

/-- With n colors of size n, the rainbow deficiency is at most d as soon as
n is smaller than the product of the next two integers after d. -/
theorem square_deficiency (F : MatchingFamily n n L R) (d : Nat)
    (hd : n < (d+1)*(d+2)) : F.HasPartialRainbow (n-d) := by
  by_cases h : n ≤ d
  · simpa [Nat.sub_eq_zero_of_le h] using emptyRainbow F
  let k := n-d-1
  have pred : n-d = k+1 := by dsimp [k]; omega
  have diff : n-k = d+1 := by dsimp [k]; omega
  rw [pred]
  apply partial_product F (by dsimp [k]; omega)
  rw [diff]
  have split : (d+1)*(d+2) = (d+1)*(d+1) + (d+1) := Nat.mul_succ _ _
  omega

/-- Explicit integer version of the square-root near-full rainbow bound. -/
theorem square_root_rainbow (F : MatchingFamily n n L R) :
    F.HasPartialRainbow (n - (Nat.sqrt (4*n+1)-1)/2) := by
  let s := Nat.sqrt (4*n+1)
  let d := (s-1)/2
  apply square_deficiency F d
  have bound : 4*n+1 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have h : s+1 ≤ 2*d+3 := by dsimp [d]; omega
  have hh := Nat.mul_le_mul h h
  have estimate := Nat.lt_of_lt_of_le bound hh
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm d 2,
    Nat.mul_left_comm d 2 d, Nat.reduceMul, Nat.mul_comm d 3] at estimate ⊢
  omega

end AharoniBerger.Solution
