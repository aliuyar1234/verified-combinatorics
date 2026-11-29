import Std

namespace Folkman.Solution.Gram

def total (is : List α) (f : α → Int) := (is.map f).sum

theorem sum_add (is : List α) (f g : α → Int) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sum_mul (is : List α) (f : α → Int) (c : Int) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]

theorem sum_swap (is : List α) (js : List β) (f : α → β → Int) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil =>
    induction js with
    | nil => rfl
    | cons j js ih => simpa [total] using ih
  | cons i is ih =>
    change total js (f i) + total is _ = total js (fun j => f i j + total is _)
    rw [ih, sum_add]

theorem sum_mono (is : List α) {f g : α → Int} (h : ∀ i ∈ is, f i ≤ g i) :
    total is f ≤ total is g := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    change f i + total is f ≤ g i + total is g
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem sum_nonneg (is : List α) {f : α → Int} (h : ∀ i ∈ is, 0 ≤ f i) :
    0 ≤ total is f := by
  induction is with
  | nil => exact Int.le_refl 0
  | cons i is ih => exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem square_nonneg (v : Int) : 0 ≤ v * v := by
  by_cases h : 0 ≤ v
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def form (is : List α) (m : α → α → Int) (x : α → Int) :=
  total is fun i => total is fun j => x i * m i j * x j

def gram (ks : List β) (l : β → α → Int) (i j : α) :=
  total ks fun k => l k i * l k j

theorem gram_nonneg (is : List α) (ks : List β) (l : β → α → Int) (x : α → Int) :
    0 ≤ form is (gram ks l) x := by
  have expand (i j : α) :
      x i * gram ks l i j * x j = total ks (fun k => x i * l k i * (x j * l k j)) := by
    unfold gram
    conv => rhs; arg 2; ext k; rw [show x i * l k i * (x j * l k j) =
      (x i * x j) * (l k i * l k j) by grind]
    rw [sum_mul]
    grind
  simp only [form, expand]
  conv => rhs; arg 2; ext i; rw [sum_swap is ks]
  rw [sum_swap is ks]
  apply sum_nonneg
  intro k _
  simp only [sum_mul]
  let v := total is (fun j => x j * l k j)
  change 0 ≤ total is (fun i => x i * l k i * v)
  conv => rhs; arg 2; ext i; rw [Int.mul_comm]
  rw [sum_mul]
  exact square_nonneg v

/-- Entrywise error in a Gram factor can be paid for by a diagonal allowance.
Both row and column sums appear so that the checked error need not be symmetric. -/
theorem residual_bound (is : List α) (r b : α → α → Int) (x : α → Int) (margin : Int)
    (bounds : ∀ i ∈ is, ∀ j ∈ is, -b i j ≤ r i j ∧ r i j ≤ b i j)
    (rows : ∀ i ∈ is, total is (fun j => b i j + b j i) ≤ 2 * margin) :
    -(2 * margin * total is (fun i => x i * x i)) ≤ 2 * form is r x := by
  have point (i) (hi : i ∈ is) (j) (hj : j ∈ is) :
      -(b i j * (x i * x i) + b i j * (x j * x j)) ≤ 2 * (x i * r i j * x j) := by
    obtain ⟨lo,up⟩ := bounds i hi j hj
    have h₁ := Int.mul_nonneg (show 0 ≤ b i j + r i j by omega)
      (square_nonneg (x i + x j))
    have h₂ := Int.mul_nonneg (show 0 ≤ b i j - r i j by omega)
      (square_nonneg (x i - x j))
    grind
  have totalBound := sum_mono is (fun i hi => sum_mono is (point i hi))
  simp only [sum_mul] at totalBound
  have budget := sum_mono is (fun i hi => Int.mul_le_mul_of_nonneg_left (rows i hi)
    (square_nonneg (x i)))
  let sq := fun i => x i * x i
  have split (i j) : -(b i j * (x i * x i) + b i j * (x j * x j)) =
      (-1) * (sq i * b i j + sq j * b i j) := by dsimp [sq]; grind
  simp only [split, sum_mul, sum_add] at totalBound
  rw [sum_swap is is (fun i j => sq j * b i j)] at totalBound
  simp only [sum_mul] at totalBound
  change total is (fun i => sq i * total is (fun j => b i j + b j i)) ≤
    total is (fun i => sq i * (2 * margin)) at budget
  simp only [sum_add, Int.mul_add] at budget
  conv at budget => rhs; arg 2; ext i; rw [Int.mul_comm]
  rw [sum_mul] at budget
  change -(2 * margin * total is sq) ≤ 2 * total is _
  omega

theorem point_mass [DecidableEq α] (is : List α) (i : α) (a : Int) (h : is.Nodup) :
    total is (fun j => if i = j then a else 0) = if i ∈ is then a else 0 := by
  induction is with
  | nil => simp [total]
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    change (if i = j then a else 0) + total js _ = _
    rw [ih tail]
    by_cases eq : i = j
    · subst i; simp [fresh]
    · simp [eq]

/-- An integer Gram factor and row error budgets certify a spectral lower bound
directly for all integer vectors. The factor may be rectangular. -/
theorem lower_of_factor [DecidableEq α] (is : List α) (ks : List β) (nodup : is.Nodup)
    (m : α → α → Int) (l : β → α → Int) (b : α → α → Int) (shift margin : Int)
    (entry : ∀ i ∈ is, ∀ j ∈ is, let err := m i j - gram ks l i j -
      (if i = j then shift else 0); -b i j ≤ err ∧ err ≤ b i j)
    (rows : ∀ i ∈ is, total is (fun j => b i j + b j i) ≤ 2 * margin) (x : α → Int) :
    (shift-margin) * total is (fun i => x i * x i) ≤ form is m x := by
  let diag := fun i j : α => if i = j then shift else 0
  let r := fun i j => m i j - gram ks l i j - diag i j
  have hr := residual_bound is r b x margin entry rows
  have hg := gram_nonneg is ks l x
  have d (i j) : x i * diag i j * x j = if i = j then shift * (x i * x i) else 0 := by
    by_cases e : i = j <;> simp [diag,e] <;> grind
  have fd : form is diag x = shift * total is (fun i => x i * x i) := by
    simp only [form,d,point_mass is _ _ nodup]
    rw [← sum_mul]
    unfold total
    congr 1
    apply List.map_congr_left
    intro i hi
    simp [hi]
  have id (i j) : x i * m i j * x j =
      (x i * gram ks l i j * x j + x i * r i j * x j) + x i * diag i j * x j := by
    dsimp [r]; grind
  have split : form is m x = form is (gram ks l) x + form is r x + form is diag x := by
    simp only [form,id,sum_add]
  rw [split,fd,Int.sub_mul]
  rw [Int.mul_assoc] at hr
  omega

/-- Pulling an integer quadratic form back through a rectangular integer
transform gives the same energy as evaluating it on transformed coordinates. -/
theorem transform_form (is : List α) (ks : List β) (u : β → α → Int)
    (h : β → β → Int) (x : α → Int) :
    form is (fun i j => total ks fun k => total ks fun l => u k i * h k l * u l j) x =
    form ks h (fun k => total is fun i => u k i * x i) := by
  have row (i j) : x i * (total ks fun k => total ks fun l => u k i * h k l * u l j) * x j =
      total ks (fun k => total ks fun l => (u k i * x i) * (h k l * (u l j * x j))) := by
    conv => rhs; arg 2; ext k; arg 2; ext l
            rw [show u k i * x i * (h k l * (u l j * x j)) =
              (x i * x j) * (u k i * h k l * u l j) by grind]
    simp only [sum_mul]
    grind
  simp only [form,row]
  conv => lhs; arg 2; ext i; rw [sum_swap is ks]
  rw [sum_swap is ks]
  congr 1
  funext k
  conv => lhs; arg 2; ext i; rw [sum_swap is ks]
  rw [sum_swap is ks]
  congr 1
  funext l
  simp only [sum_mul]
  conv => lhs; arg 2; ext i; rw [Int.mul_comm]
  rw [sum_mul]
  grind

end Folkman.Solution.Gram
