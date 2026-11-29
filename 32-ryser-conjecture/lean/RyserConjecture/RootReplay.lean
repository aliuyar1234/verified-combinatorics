import RyserConjecture.PackedForcing

namespace RyserConjecture.Replay

structure ExcludedRoot (k : Nat) where
  board : Board
  closed : Model 6 k board → False

private theorem boardPermitted (M : Model 6 k A) (x : Row) (hx : x ∈ A) :
    permits k A x = true := by
  obtain ⟨a,rfl⟩ := M.present x hx
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨b,rfl⟩ := M.present y hy
  simpa [Bool.and_eq_true,Bool.or_eq_true] using M.limited a b

/-- A cap can reject a seed directly. Otherwise its row list is checked
against the exact board of a previously verified forcing tree. -/
theorem rootTest_sound (A : Board) (root : ExcludedRoot k)
    (ok : (!(A.all fun x => permits k A x) || A == root.board) = true) :
    Model 6 k A → False := by
  intro M
  have allow : A.all (fun x => permits k A x) = true :=
    List.all_eq_true.mpr fun x hx => boardPermitted M x hx
  have equal : A = root.board := by simpa [allow] using ok
  exact root.closed (equal ▸ M)

theorem reverseRoot {A : Board} (h : Model 6 k A.reverse → False) : Model 6 k A → False := by
  intro M
  exact h { M with present := fun x hx => M.present x (by simpa using hx) }

end RyserConjecture.Replay
