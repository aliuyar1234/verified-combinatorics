import Folkman.Gram

namespace Folkman.Solution.Gram

/-- Digits are signed. The encoding itself is exactly linear over the integers. -/
def packRow (base : Int) (js : List α) (f : α → Int) : Int :=
  js.foldr (fun j acc => f j + base * acc) 0

private theorem pack_add (b : Int) (js : List α) (f g : α → Int) :
    packRow b js (fun j => f j + g j) = packRow b js f + packRow b js g := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [packRow,List.foldr_cons] at ih ⊢
    rw [ih]; grind

private theorem pack_mul (b : Int) (js : List α) (c : Int) (f : α → Int) :
    packRow b js (fun j => c*f j) = c*packRow b js f := by
  induction js with
  | nil => simp [packRow]
  | cons j js ih =>
    simp only [packRow,List.foldr_cons] at ih ⊢
    rw [ih]; grind

private theorem pack_zero (b : Int) (js : List α) : packRow b js (fun _ => 0) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => change 0 + b * packRow b js _ = 0; rw [ih]; simp

theorem pack_injective (b : Int) (js : List α) (f g : α → Int)
    (digits : ∀ j ∈ js, -b < f j - g j ∧ f j - g j < b)
    (eq : packRow b js f = packRow b js g) : ∀ j ∈ js, f j = g j := by
  induction js with
  | nil => simp
  | cons i js ih =>
    change f i + b * packRow b js f = g i + b * packRow b js g at eq
    have bound := digits i (by simp)
    have pos : 0 ≤ b := by omega
    have tails : packRow b js f = packRow b js g := by
      apply Classical.byContradiction
      intro h
      rcases Int.lt_or_gt_of_ne h with lt | gt
      · have mul := Int.mul_le_mul_of_nonneg_left
          (show 1 ≤ packRow b js g-packRow b js f by omega) pos
        rw [Int.mul_one,Int.mul_sub] at mul
        omega
      · have mul := Int.mul_le_mul_of_nonneg_left
          (show 1 ≤ packRow b js f-packRow b js g by omega) pos
        rw [Int.mul_one,Int.mul_sub] at mul
        omega
    rw [tails] at eq
    intro j mem
    rcases List.mem_cons.mp mem with e | rest
    · subst j; omega
    · exact ih (fun j hj => digits j (by simp [hj])) tails j rest

/-- One multiplication of a small integer by a packed row checks a term in
every Gram coefficient at once. The input factors may be fully dense. -/
theorem packed_gram (b : Int) (js : List α) (ks : List β) (l : β → α → Int) (i : α) :
    packRow b js (gram ks l i) = total ks (fun k => l k i * packRow b js (l k)) := by
  induction ks with
  | nil => exact pack_zero b js
  | cons k ks ih =>
    change packRow b js (fun j => l k i*l k j + gram ks l i j) = _ + total ks _
    rw [pack_add,pack_mul,ih]

theorem gram_row_of_packed (b : Int) (js : List α) (ks : List β) (l : β → α → Int)
    (i : α) (proposal : α → Int)
    (size : ∀ j ∈ js, -b < gram ks l i j-proposal j ∧ gram ks l i j-proposal j < b)
    (check : total ks (fun k => l k i*packRow b js (l k)) = packRow b js proposal) :
    ∀ j ∈ js, gram ks l i j = proposal j :=
  pack_injective b js _ _ size ((packed_gram b js ks l i).trans check)

end Folkman.Solution.Gram
