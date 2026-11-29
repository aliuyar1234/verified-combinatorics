import Folkman.Gram

namespace Folkman.Solution.PairBounds
open Gram

def dispersion (xs : List α) (x : α → Int) : Int :=
  total xs fun i => total xs fun j => (x i - x j)^2

private theorem sq (a : Int) : 0 ≤ a^2 := by
  rw [Int.pow_succ,Int.pow_one]
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem pivot (a b c : Int) : (a-b)^2 ≤ 2*((c-a)^2+(c-b)^2) := by
  have h := sq (2*c-a-b)
  grind

private theorem perm_total {xs ys : List α} (perm : xs.Perm ys) (f : α → Int) :
    total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons a _ ih => unfold total at *; simp [ih]
  | swap => simp [total,Int.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem perm_dispersion {xs ys : List α} (perm : xs.Perm ys) (x : α → Int) :
    dispersion xs x = dispersion ys x := by
  unfold dispersion
  rw [perm_total perm]
  congr 1
  funext i
  exact perm_total perm _

private theorem add_vertex (a : α) (xs : List α) (x : α → Int) :
    dispersion (a::xs) x = dispersion xs x + 2*total xs (fun i => (x a - x i)^2) := by
  unfold dispersion
  change (x a-x a)^2 + total xs _ + total xs (fun i => (x i-x a)^2 + total xs _) = _
  have eq (i : α) : (x i-x a)^2 = (x a-x i)^2 := by grind
  rw [Gram.sum_add]
  simp only [eq,Int.sub_self,Int.zero_pow (by decide : 2 ≠ 0),Int.zero_add]
  omega

theorem dispersion_nonneg (xs : List α) (x : α → Int) : 0 ≤ dispersion xs x :=
  Gram.sum_nonneg xs (fun _ _ => Gram.sum_nonneg xs (fun _ _ => sq _))

/-- The sum over ordered within-class pairs controls every pairwise difference,
with the full class size as multiplier. No division by a class mean is needed. -/
theorem pair_bound [DecidableEq α] (xs : List α) (x : α → Int) {e f : α}
    (he : e ∈ xs) (hf : f ∈ xs) :
    (xs.length : Int)*(x e-x f)^2 ≤ dispersion xs x := by
  by_cases eq : e = f
  · subst f; simpa using dispersion_nonneg xs x
  have p := List.perm_cons_erase he
  have hf' : f ∈ xs.erase e := by
    have mem := p.mem_iff.mp hf
    simpa [Ne.symm eq] using mem
  have q := List.perm_cons_erase hf'
  let rest := (xs.erase e).erase f
  have perm : (e::f::rest).Perm xs := (List.Perm.cons _ q.symm).trans p.symm
  rw [← perm.length_eq,← perm_dispersion perm,add_vertex,add_vertex]
  change ((rest.length+2 : Nat) : Int)*(x e-x f)^2 ≤
     dispersion rest x + 2*total rest (fun i => (x f-x i)^2) +
       2*((x e-x f)^2 + total rest (fun i => (x e-x i)^2))
  have h := Gram.sum_mono rest (fun i (_ : i ∈ rest) =>
    pivot (x e) (x f) (x i))
  have sum_const (l : List α) (z : Int) : total l (fun _ => z) = (l.length : Int)*z := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      change z + total l _ = ((l.length+1 : Nat) : Int) * z
      rw [ih]
      simp [Int.add_mul,Int.add_comm]
  have ef (a b : α) : (x a - x b)^2 = (x b - x a)^2 := by grind
  rw [sum_const,Gram.sum_mul,Gram.sum_add] at h
  conv at h => rhs; rw [show total rest (fun i => (x i-x e)^2) =
      total rest (fun i => (x e-x i)^2) by simp only [ef _ e]]
  conv at h => rhs; rw [show total rest (fun i => (x i-x f)^2) =
      total rest (fun i => (x f-x i)^2) by simp only [ef _ f]]
  have hn := dispersion_nonneg rest x
  simp only [Int.natCast_add,Int.ofNat_two,Int.add_mul]
  omega

end Folkman.Solution.PairBounds
