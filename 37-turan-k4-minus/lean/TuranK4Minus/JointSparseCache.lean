import TuranK4Minus.JointCache

namespace TuranK4Minus.JointCache
open FlagBound GramCache PackedDot

def Data.rowFits (c : Data) (rank i : Nat) := decide (c.coefficients i < 2^(60*rank))

def Data.shortRowOK (c : Data) (d rank i : Nat) :=
  decide (c.product i = horner base (fun _ => bias) d +
    s (List.range rank) (fun k => c.coef i k * c.column k))

private theorem horner_zero_of (f : Nat → Int) (n : Nat) (h : ∀ i<n, f i=0) :
    horner base f n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [horner,ih (fun i hi => h i (by omega)),h n (by omega)]; simp

private theorem truncate (f : Nat → Int) (r n : Nat) (le : r≤n) (off : ∀ k, r≤k → f k=0) :
    s (List.range n) f = s (List.range r) f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,List.range_succ]
    simpa only [s,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
      off (r+m) (by omega),Int.add_zero] using ih (by omega)

/-- Check only the square columns in use. A bound on each packed row certifies its zero tail. -/
def Data.sparseChecked (c : Data) (d r : Nat) (dim : d≤388) (le : r≤d)
    (fits : checkN d (c.rowFits r) = true)
    (cols : checkN r (c.columnOK d) = true)
    (rows : checkN d (c.shortRowOK d r) = true)
    (off : ∀ k, r≤k → c.column k=0) : Checked d := by
  refine ⟨c,c.valid d dim ?_ ?_⟩
  · apply List.all_eq_true.mpr
    intro k hk
    by_cases h : k<r
    · exact checkN_spec cols k h
    · apply decide_eq_true
      rw [off k (by omega)]
      symm
      apply horner_zero_of
      intro i hi
      have fit : c.coefficients i < 2^(60*r) := of_decide_eq_true (checkN_spec fits i hi)
      have pow : 2^(60*r) ≤ 2^(60*k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 60 (by omega))
      rw [Data.coef,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le fit pow)]
      rfl
  · apply List.all_eq_true.mpr
    intro i hi
    have row := of_decide_eq_true (checkN_spec rows i (List.mem_range.mp hi))
    apply decide_eq_true
    rw [truncate (fun k => c.coef i k*c.column k) r d le (fun k h => by rw [off k h,Int.mul_zero])]
    exact row

end TuranK4Minus.JointCache
