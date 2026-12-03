import InducibilityP4.SevenPSD
import InducibilityP4.SevenActions

namespace InducibilityP4.Seven
open Flags

/-- One root family on a sample of seven vertices, split into two extension arms. -/
def component (book : Book) (t : Nat) (G : FinGraph n) (xs : List (Fin n)) : Int :=
  let r := (7-t)/2
  book.local t G.adj (xs.take t) ((xs.drop t).take r) (xs.drop (t+r))

/-- Each root family is weighted by 7! divided by the number of root permutations. -/
def correction (book : Book) (G : FinGraph n) (xs : List (Fin n)) : Int :=
  5040 * component book 1 G xs + 840 * component book 3 G xs + 42 * component book 5 G xs

theorem component_map (book : Book) (t : Nat) (G : FinGraph n) (f : Fin m → Fin n) (xs) :
    component book t G (xs.map f) = component book t (G.pullback f) xs := by
  simp only [component, ← List.map_take, ← List.map_drop, Book.local_map, FinGraph.pullback]

theorem correction_map (book : Book) (G : FinGraph n) (f : Fin m → Fin n) (xs) :
    correction book G (xs.map f) = correction book (G.pullback f) xs := by
  simp only [correction, component_map]

/-- Root-conditioned positive Gram products remain positive after combining the three families. -/
theorem correction_nonneg (book : Book) (squares : List SquareData)
    (valid : ∀ s ∈ squares, s.Valid) (mat : book.matrices = (squares.map SquareData.gram).toArray)
    (G : FinGraph n) (l : List (Fin n))
    (reachable : ∀ t, (t=1 ∨ t=3 ∨ t=5) → ∀ R L : List (Fin n),
      R.length=t → L.length=(7-t)/2 → PSD.ValidTag squares (book.tag t (flagCode G.adj (R++L)))) :
    0 ≤ sample l 7 (correction book G) := by
  have h1 := PSD.sample_split_nonneg book squares valid mat l 1 3 G.adj (reachable 1 (Or.inl rfl))
  have h3 := PSD.sample_split_nonneg book squares valid mat l 3 2 G.adj (reachable 3 (Or.inr (Or.inl rfl)))
  have h5 := PSD.sample_split_nonneg book squares valid mat l 5 1 G.adj (reachable 5 (Or.inr (Or.inr rfl)))
  change 0 ≤ sample l 7 (component book 1 G) at h1
  change 0 ≤ sample l 7 (component book 3 G) at h3
  change 0 ≤ sample l 7 (component book 5 G) at h5
  change 0 ≤ sample l 7 (fun xs =>
    5040 * component book 1 G xs + 840 * component book 3 G xs + 42 * component book 5 G xs)
  simp only [sample_add, sample_mul]
  omega

theorem symmetrize_correction (book : Book) (G : FinGraph n) (orders) (xs : List (Fin n)) :
    symmetrize orders (correction book G) xs =
      5040 * symmetrize orders (component book 1 G) xs +
      840 * symmetrize orders (component book 3 G) xs +
      42 * symmetrize orders (component book 5 G) xs := by
  simp only [symmetrize, correction, total_add, total_mul]

private theorem slices_nodup (xs : List α) (t r : Nat) (h : xs.Nodup) :
    (xs.take t ++ (xs.drop t).take r).Nodup ∧ (xs.take t ++ xs.drop (t+r)).Nodup := by
  have whole : (xs.take t ++ xs.drop t).Nodup := by simpa using h
  constructor
  · exact List.Nodup.sublist ((List.take_sublist r (xs.drop t)).append_left _) whole
  · rw [← List.drop_drop]
    exact List.Nodup.sublist ((List.drop_sublist r (xs.drop t)).append_left _) whole

theorem component_complement {book : Book} {t w : Nat} {a : Actions.Tables}
    (law : Actions.Laws book t ((7-t)/2) w a) (ht : t=1 ∨ t=3 ∨ t=5)
    (G : FinGraph n) (xs : List (Fin n)) (hn : xs.Nodup) (hx : xs.length=7) :
    component book t G.complement xs = component book t G xs := by
  have shape : (xs.take t).length=t ∧ ((xs.drop t).take ((7-t)/2)).length=(7-t)/2 ∧
      (xs.drop (t+(7-t)/2)).length=(7-t)/2 := by
    rcases ht with rfl|rfl|rfl <;> simp [hx]
  have distinct := slices_nodup xs t ((7-t)/2) hn
  exact law.local_complement G _ _ _ shape.1 shape.2.1 shape.2.2 distinct.1 distinct.2

theorem correction_complement {book : Book} {w1 w3 w5 : Nat} {a1 a3 a5 : Actions.Tables}
    (h1 : Actions.Laws book 1 3 w1 a1) (h3 : Actions.Laws book 3 2 w3 a3)
    (h5 : Actions.Laws book 5 1 w5 a5) (G : FinGraph n) (xs : List (Fin n))
    (hn : xs.Nodup) (hx : xs.length=7) : correction book G.complement xs = correction book G xs := by
  unfold correction
  rw [component_complement h1 (Or.inl rfl) G xs hn hx,
    component_complement h3 (Or.inr (Or.inl rfl)) G xs hn hx,
    component_complement h5 (Or.inr (Or.inr rfl)) G xs hn hx]

end InducibilityP4.Seven
