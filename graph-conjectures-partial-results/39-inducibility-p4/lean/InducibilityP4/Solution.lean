import InducibilityP4.SmallUpper
import InducibilityP4.SevenCertificate
import InducibilityP4.Hypercube32
import InducibilityP4.Iterated

namespace InducibilityP4.Solution

/-- Starter sanity check: the 5-cycle `C₅` has 10 directed induced `P₄` paths (5 unordered). -/
def cycle5 : FinGraph 5 where
  adj u v :=
    let d := (u.val + 5 - v.val) % 5
    d == 1 || d == 4
  irrefl := by decide
  symm := by decide

theorem cycle5_p4_count : cycle5.p4DirectedCount = 10 := by
  decide

private theorem pow4_le_falling_add_six_cube (n : Nat) (hn : 4 ≤ n) :
    n ^ 4 ≤ n * (n - 1) * (n - 2) * (n - 3) + 6 * n ^ 3 := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hn2 : n = (n - 2) + 2 := by omega
  have hn3 : n = (n - 3) + 3 := by omega
  have hle1 : n - 1 ≤ n := by omega
  have hle2 : n - 2 ≤ n := by omega
  have s1 : n * n = n * (n - 1) + n := by
    calc
      n * n = n * (n - 1 + 1) := congrArg (n * ·) hn1
      _ = n * (n - 1) + n := by rw [Nat.mul_add, Nat.mul_one]
  have s2 : n * (n - 1) * n ≤ n * (n - 1) * (n - 2) + 2 * (n * n) := by
    have eq2 : n * (n - 1) * n = n * (n - 1) * (n - 2) + n * (n - 1) * 2 := by
      calc
        n * (n - 1) * n = n * (n - 1) * (n - 2 + 2) := congrArg (n * (n - 1) * ·) hn2
        _ = n * (n - 1) * (n - 2) + n * (n - 1) * 2 := Nat.mul_add _ _ _
    have b2 : n * (n - 1) * 2 ≤ 2 * (n * n) := by
      rw [Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n hle1)
    omega
  have s3 : n * (n - 1) * (n - 2) * n ≤ n * (n - 1) * (n - 2) * (n - 3) + 3 * (n * n * n) := by
    have eq3 : n * (n - 1) * (n - 2) * n =
        n * (n - 1) * (n - 2) * (n - 3) + n * (n - 1) * (n - 2) * 3 := by
      calc
        n * (n - 1) * (n - 2) * n = n * (n - 1) * (n - 2) * (n - 3 + 3) :=
          congrArg (n * (n - 1) * (n - 2) * ·) hn3
        _ = n * (n - 1) * (n - 2) * (n - 3) + n * (n - 1) * (n - 2) * 3 := Nat.mul_add _ _ _
    have b3a : n * (n - 1) * (n - 2) ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left n hle1) hle2
    have b3 : n * (n - 1) * (n - 2) * 3 ≤ 3 * (n * n * n) := by
      rw [Nat.mul_comm _ 3]
      exact Nat.mul_le_mul_left 3 b3a
    omega
  have hpow3 : n ^ 3 = n * n * n := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hpow4 : n ^ 4 = n * n * (n * n) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have t1 : n * n * (n * n) = n * (n - 1) * n * n + n * n * n := by
    calc
      n * n * (n * n) = (n * (n - 1) + n) * (n * n) := congrArg (· * (n * n)) s1
      _ = n * (n - 1) * (n * n) + n * (n * n) := Nat.add_mul _ _ _
      _ = n * (n - 1) * n * n + n * n * n := by simp only [Nat.mul_assoc]
  have t2 : n * (n - 1) * n * n ≤ n * (n - 1) * (n - 2) * n + 2 * (n * n * n) := by
    have m2 := Nat.mul_le_mul_right n s2
    rw [Nat.add_mul] at m2
    have eq2a : 2 * (n * n) * n = 2 * (n * n * n) := by
      simp only [Nat.mul_assoc]
    rw [eq2a] at m2
    exact m2
  rw [hpow4, hpow3]
  omega

/-- Every all-orders blowup upper bound `Target_InducibilityP4_AllOrders p q` implies the
    standard asymptotic inducibility upper bound `Target_InducibilityP4_Asymptotic p q`. -/
theorem allOrders_implies_asymptotic {p q : Nat}
    (h : Target_InducibilityP4_AllOrders p q) :
    Target_InducibilityP4_Asymptotic p q := by
  rcases h with ⟨hq, hbound⟩
  refine ⟨hq, ?_⟩
  intro a b hb hlt
  refine ⟨6 * a * q + 4, ?_⟩
  intro n hn G
  have h1 : q * (12 * G.p4DirectedCount) ≤ p * n ^ 4 := hbound n G
  have h2 : q * (b * (12 * G.p4DirectedCount)) ≤ (p * b) * n ^ 4 := by
    calc
      q * (b * (12 * G.p4DirectedCount)) = b * (q * (12 * G.p4DirectedCount)) := by
        rw [Nat.mul_left_comm]
      _ ≤ b * (p * n ^ 4) := Nat.mul_le_mul_left b h1
      _ = (p * b) * n ^ 4 := by rw [← Nat.mul_assoc, Nat.mul_comm b p]
  have hn4 : 4 ≤ n := by omega
  have hfall : n ^ 4 ≤ n * (n - 1) * (n - 2) * (n - 3) + 6 * n ^ 3 :=
    pow4_le_falling_add_six_cube n hn4
  have haq_fall :
      (a * q) * n ^ 4 ≤
        (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) + (a * q) * (6 * n ^ 3) := by
    calc
      (a * q) * n ^ 4 ≤ (a * q) * (n * (n - 1) * (n - 2) * (n - 3) + 6 * n ^ 3) :=
        Nat.mul_le_mul_left (a * q) hfall
      _ = (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) + (a * q) * (6 * n ^ 3) :=
        Nat.mul_add _ _ _
  have h6 : (a * q) * (6 * n ^ 3) ≤ n ^ 4 := by
    have h6n : 6 * a * q ≤ n := by omega
    calc
      (a * q) * (6 * n ^ 3) = (6 * a * q) * n ^ 3 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (a * q) 6, Nat.mul_assoc 6 a q]
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) h6n
      _ = n ^ 4 := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
  have hpb1 : p * b + 1 ≤ a * q := hlt
  have hstep : (p * b) * n ^ 4 + n ^ 4 ≤ (a * q) * n ^ 4 := by
    calc
      (p * b) * n ^ 4 + n ^ 4 = (p * b + 1) * n ^ 4 := by
        rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a * q) * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) hpb1
  have hfinal_mul :
      (p * b) * n ^ 4 ≤ (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) := by
    have hsum :
        (p * b) * n ^ 4 + (a * q) * (6 * n ^ 3) ≤
          (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) + (a * q) * (6 * n ^ 3) :=
      calc
        (p * b) * n ^ 4 + (a * q) * (6 * n ^ 3)
            ≤ (p * b) * n ^ 4 + n ^ 4 := Nat.add_le_add_left h6 _
        _ ≤ (a * q) * n ^ 4 := hstep
        _ ≤ (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) + (a * q) * (6 * n ^ 3) := haq_fall
    exact Nat.le_of_add_le_add_right hsum
  have hq_le :
      q * (b * (12 * G.p4DirectedCount)) ≤
        q * (a * (n * (n - 1) * (n - 2) * (n - 3))) := by
    calc
      q * (b * (12 * G.p4DirectedCount)) ≤ (p * b) * n ^ 4 := h2
      _ ≤ (a * q) * (n * (n - 1) * (n - 2) * (n - 3)) := hfinal_mul
      _ = q * (a * (n * (n - 1) * (n - 2) * (n - 3))) := by
        rw [Nat.mul_comm a q, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hq_le hq

/-- The usual asymptotic upper bound and the frozen all-orders bound are equivalent. -/
theorem allOrders_iff_asymptotic {p q : Nat} :
    Target_InducibilityP4_AllOrders p q ↔ Target_InducibilityP4_Asymptotic p q :=
  ⟨allOrders_implies_asymptotic, InducibilityP4.asymptotic_implies_allOrders⟩

/-- Kielak's construction from Section 6.3 of his 2023 thesis. -/
theorem kielak_lower : Target_InducibilityP4_Lower 6600 32767 := by
  obtain ⟨_, h⟩ := FinGraph.Iteration.lower_of_iterated Hypercube32.graph (by decide)
  rw [Hypercube32.p4DirectedCount] at h
  refine ⟨by decide, ?_⟩
  intro a b hb hlt
  apply h a b hb
  calc
    a * (32 ^ 4 - 32) = (a * 32767) * 32 := (Nat.mul_assoc a 32767 32).symm
    _ < (6600 * b) * 32 := Nat.mul_lt_mul_of_pos_right hlt (by decide)
    _ = (12 * 17600) * b := by rw [Nat.mul_right_comm]

/-- The verified 2023 construction exceeds the frozen 2015 lower threshold. -/
theorem beat_EvenZoharLinial2015 : Target_Beat_EvenZoharLinial2015 :=
  ⟨6600, 32767, by decide, by decide, kielak_lower⟩

/-- An integer five-host flag certificate, checked for arbitrary graph order. -/
theorem five_host_upper : Target_InducibilityP4_AllOrders 218583052253 1000000000000 :=
  SmallUpper.Five.upper

/-- The seven-vertex square certificate bounds the path density at every graph order. -/
theorem seven_host_upper :
    Target_InducibilityP4_AllOrders 64551166987196613 312500000000000000 := Seven.upper

end InducibilityP4.Solution
