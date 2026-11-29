import CaccettaHaggkvist.OutRegularBlowup

namespace CaccettaHaggkvist.Density

abbrev Six (α : Type) := α → α → α → α → α → α → Int

def total6 (l : List α) (f : Six α) : Int :=
  s l fun a => s l fun b => s l fun c => s l fun d => s l fun e => s l (f a b c d e)

theorem total6_add (l : List α) (f g : Six α) :
    total6 l (fun a b c d e k => f a b c d e k + g a b c d e k) = total6 l f + total6 l g := by
  simp only [total6, s_add]

theorem total6_mul (l : List α) (w : Int) (f : Six α) :
    total6 l (fun a b c d e k => w * f a b c d e k) = w * total6 l f := by
  simp only [total6, s_mul]

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  cases x <;> simp [Int.negSucc_mul_negSucc] <;> apply Int.mul_nonneg <;> omega

theorem total6_square0 (l : List α) (f : α → α → α → Int) :
    0 ≤ total6 l (fun a b c d e k => f a b c * f d e k) := by
  simp only [total6, s_mul, s_mul_right]
  exact square_nonneg _

theorem total6_square2 (l : List α) (f : α → α → α → α → Int) :
    0 ≤ total6 l (fun a b c d e k => f a b c d * f a b e k) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b
  simp only [s_mul, s_mul_right]
  exact square_nonneg _

theorem total6_square4 (l : List α) (f : α → α → α → α → α → Int) :
    0 ≤ total6 l (fun a b c d e k => f a b c d e * f a b c d k) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b
  apply s_nonneg; intro c; apply s_nonneg; intro d
  simp only [s_mul, s_mul_right]
  exact square_nonneg _

theorem total6_rows (l : List α) (rows : List β) (term : β → Six α)
    (h : ∀ i ∈ rows, 0 ≤ total6 l (term i)) :
    0 ≤ total6 l (fun a b c d e k => s rows (fun i => term i a b c d e k)) := by
  induction rows with
  | nil => simp [s, total6, List.map_const']
  | cons i rows ih =>
    change 0 ≤ total6 l (fun a b c d e k => term i a b c d e k + s rows _)
    rw [total6_add]
    exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem total6_neg (l : List α) (ne : l ≠ []) (f : Six α)
    (h : ∀ a b c d e k, f a b c d e k < 0) : total6 l f < 0 := by
  unfold total6
  repeat' (apply s_neg_of l ne; intro)
  apply h

theorem six_position_bound {p q} (hq : 0 < q)
    (raw : ∀ {n}, OrientedGraph n → Six (Fin n))
    (nonnegative : ∀ {n} (G : OrientedGraph n), ¬G.HasDirectedTriangle →
      (∀ x, q * G.outDeg x = p*n) →
      (∀ (parents : List (Fin n)), parents ≠ [] → ∀ w,
        (∀ t ∈ parents, t = w ∨ G.arc t w = true) →
        0 ≤ s (List.finRange n) (locTerm G p q parents)) →
      0 ≤ total6 (List.finRange n) (raw G))
    (negative : ∀ {n}, 0 < n → ∀ G : OrientedGraph n, ¬G.HasDirectedTriangle →
      total6 (List.finRange n) (raw G) < 0) : Target_CH_Oriented p q := by
  apply regular_witness_implies_target hq
  intro n hn G free reg loc
  exact (Int.not_lt.mpr (nonnegative G free reg loc)) (negative hn G free)

end CaccettaHaggkvist.Density
