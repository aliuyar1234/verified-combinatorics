import CaccettaHaggkvist.FlagProof6

namespace CaccettaHaggkvist.Density

/-- The contribution is zero when the proposed root does not witness its parents. -/
def witnessedTerm {n} (G : OrientedGraph n) (p q : Nat) (parents : List (Fin n))
    (w z : Fin n) : Int :=
  if parents ≠ [] ∧ ∀ t ∈ parents, t = w ∨ G.arc t w = true then locTerm G p q parents z else 0

theorem witnessedTerm_sum {n p q} (G : OrientedGraph n)
    (hw : ∀ (parents : List (Fin n)), parents ≠ [] → ∀ w,
      (∀ t ∈ parents, t = w ∨ G.arc t w = true) →
      0 ≤ s (List.finRange n) (locTerm G p q parents))
    (parents : List (Fin n)) (w : Fin n) :
    0 ≤ s (List.finRange n) (witnessedTerm G p q parents w) := by
  unfold witnessedTerm
  split
  · rename_i h
    exact hw parents h.1 w h.2
  · simp [s_const]

private theorem square (a : Int) : 0 ≤ a * a := by
  cases a <;> simp [Int.negSucc_mul_negSucc] <;> apply Int.mul_nonneg <;> omega

/-- Each weight may depend on the roots. Only its sum over the test position
must be nonnegative, so this applies to the signed witnessedTerm. -/
theorem witnessedSquare3 (l : List α) (w f : α → α → α → α → Int)
    (hw : ∀ a b c, 0 ≤ s l (w a b c)) :
    0 ≤ total6 l (fun a b c z x y => w a b c z * (f a b c x * f a b c y)) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (hw a b c) (square _)

theorem witnessedSquare1 (l : List α) (w : α → α → Int) (f : α → α → α → Int)
    (hw : ∀ a, 0 ≤ s l (w a)) :
    0 ≤ total6 l (fun a z b c d e => w a z * (f a b c * f a d e)) := by
  apply s_nonneg; intro a
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (hw a) (square _)

theorem doubleWitnessedSquare2 (l : List α) (u w f : α → α → α → Int)
    (hu : ∀ a b, 0 ≤ s l (u a b)) (hw : ∀ a b, 0 ≤ s l (w a b)) :
    0 ≤ total6 l (fun a b z t x y => u a b z * (w a b t * (f a b x * f a b y))) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (hu a b) (Int.mul_nonneg (hw a b) (square _))

theorem tripleWitnessedSquare1 (l : List α) (w f : α → α → Int)
    (hw : ∀ a, 0 ≤ s l (w a)) :
    0 ≤ total6 l (fun a z t u x y => w a z * (w a t * (w a u * (f a x * f a y)))) := by
  apply s_nonneg; intro a
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (hw a) (Int.mul_nonneg (hw a) (Int.mul_nonneg (hw a) (square _)))

theorem witnessedProduct1 (l : List α) (w1 w2 w3 w4 w5 : α → α → Int)
    (h1 : ∀ a, 0 ≤ s l (w1 a))
    (h2 : ∀ a, 0 ≤ s l (w2 a))
    (h3 : ∀ a, 0 ≤ s l (w3 a))
    (h4 : ∀ a, 0 ≤ s l (w4 a))
    (h5 : ∀ a, 0 ≤ s l (w5 a)) :
    0 ≤ total6 l (fun a x y z u v =>
      w1 a x * (w2 a y * (w3 a z * (w4 a u * (w5 a v))))) := by
  apply s_nonneg; intro a
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (h1 a) (Int.mul_nonneg (h2 a) (Int.mul_nonneg (h3 a) (Int.mul_nonneg (h4 a) (h5 a))))

theorem witnessedProduct2 (l : List α) (w1 w2 w3 w4 : α → α → α → Int)
    (h1 : ∀ a b, 0 ≤ s l (w1 a b))
    (h2 : ∀ a b, 0 ≤ s l (w2 a b))
    (h3 : ∀ a b, 0 ≤ s l (w3 a b))
    (h4 : ∀ a b, 0 ≤ s l (w4 a b)) :
    0 ≤ total6 l (fun a b x y z u =>
      w1 a b x * (w2 a b y * (w3 a b z * (w4 a b u)))) := by
  apply s_nonneg; intro a
  apply s_nonneg; intro b
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (h1 a b) (Int.mul_nonneg (h2 a b) (Int.mul_nonneg (h3 a b) (h4 a b)))

theorem witnessedProduct3 (l : List α) (w1 w2 w3 : α → α → α → α → Int)
    (h1 : ∀ a b c, 0 ≤ s l (w1 a b c))
    (h2 : ∀ a b c, 0 ≤ s l (w2 a b c))
    (h3 : ∀ a b c, 0 ≤ s l (w3 a b c)) :
    0 ≤ total6 l (fun a b c x y z =>
      w1 a b c x * (w2 a b c y * (w3 a b c z))) := by
  apply s_nonneg; intro a
  apply s_nonneg; intro b
  apply s_nonneg; intro c
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (h1 a b c) (Int.mul_nonneg (h2 a b c) (h3 a b c))

theorem witnessedProduct4 (l : List α) (w1 w2 : α → α → α → α → α → Int)
    (h1 : ∀ a b c d, 0 ≤ s l (w1 a b c d))
    (h2 : ∀ a b c d, 0 ≤ s l (w2 a b c d)) :
    0 ≤ total6 l (fun a b c d x y =>
      w1 a b c d x * (w2 a b c d y)) := by
  apply s_nonneg; intro a
  apply s_nonneg; intro b
  apply s_nonneg; intro c
  apply s_nonneg; intro d
  simp only [s_mul, s_mul_right]
  exact Int.mul_nonneg (h1 a b c d) (h2 a b c d)

end CaccettaHaggkvist.Density
