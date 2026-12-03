import InducibilityP4.SevenSemantic

namespace InducibilityP4.Seven.PSD

open Flags

/-- The quotient selects a square and the remainder selects a column in that square. -/
def ValidTag (squares : List SquareData) (tag : Nat) : Prop :=
  ∃ s, squares[tag / 128]? = some s ∧ tag % 128 < s.flags

private def decode (s : SquareData) (index tag : Nat) : Option (Fin s.flags) :=
  if h : tag / 128 = index ∧ tag % 128 < s.flags then some ⟨tag % 128,h.2⟩ else none

private def factors (squares : List SquareData) : List (Nat → Int) :=
  (List.finRange squares.length).flatMap fun i =>
    squares[i.val].features (decode squares[i.val] i.val)

private theorem total_flatMap (xs : List α) (g : α → List β) (f : β → Int) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [total, List.flatMap_cons, List.map_append, List.sum_append] using ih

private theorem total_indicator [DecidableEq α] (xs : List α) (hn : xs.Nodup) (i : α) (v : Int) :
    total xs (fun j => if j = i then v else 0) = if i ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨hna,hn⟩ := List.nodup_cons.mp hn
    change (if a = i then v else 0) + total xs _ = _
    rw [ih hn]
    by_cases h : a = i
    · subst i; simp [hna]
    · simp [h, Ne.symm h]

private theorem eval_factors (book : Book) (squares : List SquareData)
    (valid : ∀ s ∈ squares, s.Valid) (mat : book.matrices = (squares.map SquareData.gram).toArray)
    (a b : Nat) (ha : ValidTag squares a) (hb : ValidTag squares b) :
    total (factors squares) (fun f => f a * f b) = book.term a b := by
  obtain ⟨sa,ha,hia⟩ := ha
  obtain ⟨sb,hb,hib⟩ := hb
  obtain ⟨ia,hsa⟩ := List.getElem?_eq_some_iff.mp ha
  let i : Fin squares.length := ⟨a / 128,ia⟩
  rw [factors,total_flatMap]
  calc
    _ = total (List.finRange squares.length) (fun j => if j = i then book.term a b else 0) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [SquareData.eval_features (valid _ (List.getElem_mem j.isLt))]
      by_cases h : j = i
      · subst j
        have hma : book.matrices[a / 128]? = some sa.gram := by
          simp [mat, ha]
        by_cases he : a / 128 = b / 128
        · have hs : sa = sb := by
            rw [← he,ha] at hb
            exact Option.some.inj hb
          subst sb
          simp [decode, i, hsa, hia, hib, ← he, Book.term, hma]
        · simp [decode, i, hsa, hia, he, Ne.symm he, Book.term]
      · have h' : a / 128 ≠ j.val := by
          intro e
          apply h
          exact Fin.ext e.symm
        simp [decode, h', h]
    _ = book.term a b := by
      rw [total_indicator _ (List.nodup_finRange _) i]
      simp [List.mem_finRange]

/-- Conditioning on the ordered roots leaves two independently sampled arms.
Each packed Gram factor therefore contributes the square of a single arm sum. -/
theorem sample_nonneg (book : Book) (squares : List SquareData)
    (valid : ∀ s ∈ squares, s.Valid)
    (mat : book.matrices = (squares.map SquareData.gram).toArray)
    (l : List α) (t r : Nat) (adj : α → α → Bool)
    (reachable : ∀ R L : List α, R.length = t → L.length = r →
      ValidTag squares (book.tag t (flagCode adj (R ++ L)))) :
    0 ≤ sample l t (fun R => sample l r (fun L => sample l r (fun A => book.local t adj R L A))) := by
  rw [← show sample l t (fun _ => 0) = 0 by simp [sample_const]]
  apply sample_mono
  intro R hR
  let tag (L : List α) := book.tag t (flagCode adj (R ++ L))
  let row (f : Nat → Int) (L : List α) := f (tag L)
  have eq : sample l r (fun L => sample l r (fun A => book.local t adj R L A)) =
      sample l r (fun L => sample l r (fun A => total (factors squares) (fun f => row f L * row f A))) := by
    apply sample_congr
    intro L hL
    apply sample_congr
    intro A hA
    exact (eval_factors book squares valid mat (tag L) (tag A)
      (reachable R L hR hL) (reachable R A hR hA)).symm
  rw [eq,gram_identity]
  simpa only [total_const,Int.mul_zero] using
    total_mono (factors squares) (fun _ => 0) (fun f => sample l r (row f) * sample l r (row f))
      (fun f _ => by simpa [Int.pow_succ] using Int.sq_nonneg (sample l r (row f)))

/-- The same Gram inequality for the consecutive slices of one ordered sample. -/
theorem sample_split_nonneg (book : Book) (squares : List SquareData)
    (valid : ∀ s ∈ squares, s.Valid)
    (mat : book.matrices = (squares.map SquareData.gram).toArray)
    (l : List α) (t r : Nat) (adj : α → α → Bool)
    (reachable : ∀ R L : List α, R.length = t → L.length = r →
      ValidTag squares (book.tag t (flagCode adj (R ++ L)))) :
    0 ≤ sample l (t + (r+r)) (fun xs =>
      book.local t adj (xs.take t) ((xs.drop t).take r) (xs.drop (t+r))) := by
  rw [sample_append]
  calc
    0 ≤ _ := sample_nonneg book squares valid mat l t r adj reachable
    _ = _ := by
      apply sample_congr
      intro R hR
      rw [sample_append]
      apply sample_congr
      intro L hL
      apply sample_congr
      intro A _
      simp only [← List.drop_drop, List.take_left' hR, List.drop_left' hR,
        List.take_left' hL, List.drop_left' hL]

end InducibilityP4.Seven.PSD
