import CaccettaHaggkvist.Defs

namespace CaccettaHaggkvist.Density

def s (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem s_add (l : List α) (f g : α → Int) :
    s l (fun x => f x + g x) = s l f + s l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [s] at *; omega

theorem s_neg (l : List α) (f : α → Int) :
    s l (fun x => -f x) = -s l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [s] at *; omega

theorem s_mul (l : List α) (b : Int) (f : α → Int) :
    s l (fun x => b * f x) = b * s l f := by
  induction l with
  | nil => simp [s]
  | cons a l ih => simp [s, Int.mul_add] at *; omega

theorem s_mul_right (l : List α) (b : Int) (f : α → Int) :
    s l (fun x => f x * b) = s l f * b := by simp only [Int.mul_comm _ b, s_mul]

theorem s_const (l : List α) (b : Int) : s l (fun _ => b) = (l.length : Int)*b := by
  induction l with
  | nil => simp [s]
  | cons a l ih => simp [s, Int.add_mul] at *; omega

theorem s_comm (l : List α) (k : List β) (f : α → β → Int) :
    s l (fun x => s k (f x)) = s k (fun y => s l (fun x => f x y)) := by
  induction l with
  | nil => simp [s, List.map_const']
  | cons a l ih =>
    change s k (f a) + s l _ = s k (fun y => f a y + s l _)
    rw [ih, s_add]

theorem s_nonneg (l : List α) (f : α → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ s l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => exact Int.add_nonneg (h a) ih

theorem s_neg_of (l : List α) (hl : l ≠ []) (f : α → Int) (h : ∀ x, f x < 0) : s l f < 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simpa [s] using h a
    | cons b t => exact Int.add_neg (h a) (ih (by simp))

abbrev Five (α : Type) := α → α → α → α → α → Int

def total (l : List α) (f : Five α) : Int :=
  s l fun a => s l fun b => s l fun c => s l fun d => s l (f a b c d)

theorem total_add (l : List α) (f g : Five α) :
    total l (fun a b c d e => f a b c d e + g a b c d e) = total l f + total l g := by
  simp only [total, s_add]

theorem total_neg (l : List α) (f : Five α) :
    total l (fun a b c d e => -f a b c d e) = -total l f := by simp only [total, s_neg]

theorem total_mul (l : List α) (z : Int) (f : Five α) :
    total l (fun a b c d e => z * f a b c d e) = z * total l f := by simp only [total, s_mul]

private theorem squareNonneg (x : Int) : 0 ≤ x*x := by
  cases x <;> simp [Int.negSucc_mul_negSucc] <;> apply Int.mul_nonneg <;> omega

theorem total_sq0 (l : List α) (f : α → α → Int) :
    0 ≤ total l (fun a b c d _ => f a b * f c d) := by
  simp only [total, s_const, ← Int.mul_assoc, s_mul_right, s_mul]
  rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (squareNonneg _)

theorem total_sq1 (l : List α) (f : α → α → α → Int) :
    0 ≤ total l (fun a b c d e => f a b c * f a d e) := by
  apply s_nonneg; intro a
  simp only [s_mul, s_mul_right]
  apply squareNonneg

theorem total_sq2 (l : List α) (f : α → α → α → Int) :
    0 ≤ total l (fun a b c d _ => f a b c * f a b d) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b
  simp only [s_const, ← Int.mul_assoc, s_mul_right, s_mul]
  rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (squareNonneg _)

theorem total_sq3 (l : List α) (f : α → α → α → α → Int) :
    0 ≤ total l (fun a b c d e => f a b c d * f a b c e) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c
  simp only [s_mul, s_mul_right]
  apply squareNonneg

theorem total_rows (l : List α) (rows : List β) (term : β → Five α)
    (h : ∀ b, 0 ≤ total l (term b)) :
    0 ≤ total l (fun a b c d e => s rows (fun i => term i a b c d e)) := by
  induction rows with
  | nil => simp [s, total, List.map_const']
  | cons r rows ih =>
    change 0 ≤ total l (fun a b c d e => term r a b c d e + s rows _)
    rw [total_add]; exact Int.add_nonneg (h r) ih

theorem s_arc {n} (G : OrientedGraph n) (a : Fin n) (l : List (Fin n)) :
    s l (fun x => if G.arc a x then 1 else 0) = ((l.filter (G.arc a)).length : Int) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : G.arc a x <;> simp [s, h] at * <;> omega

theorem total_degree {n} (G : OrientedGraph n) (p q : Nat) (h : G.MinOutDegRatio p q)
    (w : Fin n → Fin n → Fin n → Fin n → Nat) :
    0 ≤ total (List.finRange n) (fun a b c d e =>
      (w a b c d : Int) * ((q : Int) * (if G.arc a e then 1 else 0) + -(p : Int))) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c
  apply s_nonneg; intro d
  rw [s_mul, s_add, s_mul, s_arc, s_const, List.length_finRange]
  have hh := h a
  change p*n ≤ q*((List.finRange n).filter (G.arc a)).length at hh
  rw [Int.mul_neg, Int.mul_comm (n : Int)]
  exact Int.mul_nonneg (by omega) (by omega)

end CaccettaHaggkvist.Density
