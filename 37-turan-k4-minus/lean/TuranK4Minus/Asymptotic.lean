import TuranK4Minus.Targets

namespace TuranK4Minus

/-- An all-orders cubic bound gives the bound with the usual sampling denominator. -/
theorem asymptotic_of_all_orders {p q : Nat} (h : Target_Turan_K4Minus p q) :
    Target_Turan_K4Minus_Asymptotic p q := by
  intro a b _ gap
  refine ⟨3 * (a*q) + 2, ?_⟩
  intro n hn H hf
  have hq : 0 < q := by cases q <;> simp_all
  have hc := Nat.mul_le_mul_right (n*n*n) (Nat.succ_le_of_lt gap)
  have he := Nat.mul_le_mul_left b (h n H hf)
  have herr := Nat.mul_le_mul_right (n*n) (show 3*(a*q) ≤ n by omega)
  have hid : (a*q)*(n*(n-1)*(n-2)) + (3*(a*q))*(n*n) =
      (a*q)*(n*n*n) + 2*(a*q)*n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    subst n
    simp [Nat.add_comm 2 k, Nat.add_mul, Nat.mul_add]
    grind
  have hcancel : q*(b*H.orderedEdgeCount) ≤ q*(a*(n*(n-1)*(n-2))) := by
    grind
  exact Nat.le_of_mul_le_mul_left hcancel hq

end TuranK4Minus
