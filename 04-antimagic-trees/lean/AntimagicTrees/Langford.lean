namespace AntimagicTrees

/-- A perfect Langford sequence in zero-based positions. The indexed pairs
    cover each position once and realize every difference in the prescribed interval. -/
structure PerfectLangford (d t : Nat) where
  left : Fin t → Nat
  right : Fin t → Nat
  bounds : ∀ i, left i < right i ∧ right i < 2*t
  left_inj : ∀ i j, left i = left j → i = j
  right_inj : ∀ i j, right i = right j → i = j
  separated : ∀ i j, left i ≠ right j
  covers : ∀ x, x < 2*t → ∃ i, left i = x ∨ right i = x
  diff_inj : ∀ i j, right i - left i = right j - left j → i = j
  differences : ∀ x, d ≤ x → x < d+t → ∃ i, right i - left i = x

private def doubleAt (t x : Nat) := if 2*x < t then 2*x else 2*x-t

/-- At the minimal positive order 2d−1, modular doubling matches the two halves. -/
def extremalLangford (d : Nat) (hd : 0 < d) : PerfectLangford d (2*d-1) where
  left i := i.val
  right i := (2*d-1) + doubleAt (2*d-1) i.val
  bounds i := by have := i.isLt; unfold doubleAt; split <;> omega
  left_inj _ _ h := Fin.ext h
  right_inj i j h := by
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    unfold doubleAt at h
    split at h <;> split at h <;> omega
  separated i j := by have := i.isLt; omega
  covers x hx := by
    let t := 2*d-1
    by_cases low : x < t
    · exact ⟨⟨x,low⟩,Or.inl rfl⟩
    · let y := x-t
      by_cases even : y % 2 = 0
      · refine ⟨⟨y/2,by dsimp [y,t] at *; omega⟩,Or.inr ?_⟩
        dsimp [y,t,doubleAt] at *
        split <;> omega
      · refine ⟨⟨(y+t)/2,by dsimp [y,t] at *; omega⟩,Or.inr ?_⟩
        dsimp [y,t,doubleAt] at *
        split <;> omega
  diff_inj i j h := by
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    unfold doubleAt at h
    split at h <;> split at h <;> omega
  differences x lo hi := by
    by_cases h : x < 2*d-1
    · refine ⟨⟨x,h⟩,?_⟩
      dsimp [doubleAt]
      split <;> omega
    · refine ⟨⟨x-(2*d-1),by omega⟩,?_⟩
      dsimp [doubleAt]
      split <;> omega

end AntimagicTrees
