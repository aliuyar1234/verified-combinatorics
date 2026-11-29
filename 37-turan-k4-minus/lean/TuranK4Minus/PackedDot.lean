import TuranK4Minus.FlagBound

namespace TuranK4Minus.PackedDot
open FlagBound (s)

-- Horner identities adapted from CaccettaHaggkvist.PackedGram6.
/-- Evaluate a vector at a large integer base using Horner's rule. -/
def horner (b : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => b * horner b f n + f n

private theorem horner_add (b : Int) (f g : Nat → Int) (n : Nat) :
    horner b (fun i => f i + g i) n = horner b f n + horner b g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [horner, ih, Int.mul_add]; omega

private theorem horner_scale (b a : Int) (f : Nat → Int) (n : Nat) :
    horner b (fun i => a*f i) n = a*horner b f n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => simp only [horner, ih, Int.mul_add]; ac_rfl

private theorem horner_zero (b : Int) (n : Nat) : horner b (fun _ => 0) n = 0 := by
  induction n <;> simp [horner, *]

private theorem horner_rows (b : Int) (l : List α) (f : α → Nat → Int) (n : Nat) :
    horner b (fun i => s l (fun k => f k i)) n = s l (fun k => horner b (f k) n) := by
  induction l with
  | nil => exact horner_zero b n
  | cons a l ih =>
    change horner b (fun i => f a i + s l _) n = horner b (f a) n + s l _
    rw [horner_add, ih]

private theorem abs_sum_le (l : List α) (f : α → Int) (M : Nat)
    (h : ∀ k ∈ l, (f k).natAbs ≤ M) : (s l f).natAbs ≤ l.length*M := by
  induction l with
  | nil => simp [s]
  | cons a l ih =>
    change (f a + s l f).natAbs ≤ (l.length+1)*M
    exact Nat.le_trans (Int.natAbs_add_le ..) (by
      have ha := h a (by simp)
      have hl := ih (fun k hk => h k (by simp [hk]))
      rw [Nat.succ_mul]; omega)


def base : Int := 2^144
def bias : Int := 2^143

def digit (v : Int) (n j : Nat) : Int := v / base^(n-1-j) % base - bias

private theorem digit_horner (f : Nat → Int) (n j : Nat) (hj : j < n)
    (bound : ∀ i < n, 0 ≤ f i + bias ∧ f i + bias < base) :
    digit (horner base (fun i => f i + bias) n) n j = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := bound n (by omega)
    let word := horner base (fun i => f i + bias) n
    change digit (base*word+(f n+bias)) (n+1) j = _
    by_cases eq : j=n
    · subst j
      simp only [digit,Nat.add_sub_cancel,Nat.sub_self,Int.pow_zero,Int.ediv_one]
      rw [Int.add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hn.1 hn.2]
      omega
    · have small : j<n := by omega
      have prefix_eq := ih small (fun i hi => bound i (by omega))
      have exp : (n+1)-1-j = (n-1-j)+1 := by omega
      unfold digit
      rw [exp,Int.pow_succ,Int.mul_comm (_^_) base,← Int.ediv_ediv_of_nonneg (by decide : 0 ≤ base)]
      rw [Int.mul_add_ediv_left _ _ (by decide : base ≠ 0),Int.ediv_eq_zero_of_lt hn.1 hn.2,Int.add_zero]
      exact prefix_eq

/-- A packed row verifies all its dot products with one integer identity. -/
theorem correct (n : Nat) (coef : Nat → Nat → Int) (column packed : Nat → Int)
    (col_ok : ∀ k < n, column k = horner base (fun i => coef i k) n)
    (row_ok : ∀ i < n, packed i = horner base (fun _ => bias) n +
      s (List.range n) (fun k => coef i k * column k))
    (radius : Nat) (size : (n*radius*radius : Nat) < bias)
    (bounded : ∀ i < n, ∀ k < n, (coef i k).natAbs ≤ radius)
    (i j : Nat) (hi : i<n) (hj : j<n) :
    digit (packed i) n j = s (List.range n) (fun k => coef i k * coef j k) := by
  let f (a : Nat) := s (List.range n) (fun k => coef i k * coef a k)
  have pack : packed i = horner base (fun a => f a + bias) n := by
    rw [row_ok i hi,horner_add,Int.add_comm]
    congr 1
    unfold f
    rw [horner_rows]
    apply congrArg List.sum; apply List.map_congr_left
    intro k hk; rw [horner_scale, col_ok k (List.mem_range.mp hk)]
  rw [pack]; apply digit_horner f n j hj
  intro a ha
  have h := abs_sum_le (List.range n) (fun k => coef i k * coef a k) (radius*radius) (by
    intro k hk
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (bounded i hi _ (List.mem_range.mp hk)) (bounded a ha _ (List.mem_range.mp hk)))
  change 0 ≤ f a+bias ∧ f a+bias < base
  change (f a).natAbs ≤ _ at h
  simp only [List.length_range,← Nat.mul_assoc] at h
  have twice : base=2*bias := by decide
  omega

end TuranK4Minus.PackedDot
