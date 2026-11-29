import GracefulTrees.AlphaReverse

namespace GracefulTrees

/-- An alternating low/high labeling of the path on q+1 vertices. -/
private def zigzag (q i : Nat) := if i%2 = 0 then i/2 else q-i/2

private theorem zigzagBound {q i : Nat} (h : i ≤ q) : zigzag q i ≤ q := by
  unfold zigzag; split <;> omega

private theorem zigzagInj {q i j : Nat} (hi : i ≤ q) (hj : j ≤ q)
    (eq : zigzag q i = zigzag q j) : i = j := by
  unfold zigzag at eq; split at eq <;> split at eq <;> omega

private theorem zigzagWeight {q i : Nat} (h : i < q) :
    absDiff (zigzag q i) (zigzag q (i+1)) = q-i := by
  unfold zigzag absDiff; (repeat' split) <;> omega

/-- Vertex one carries zero for every positive path length; the end carries
the maximum and subsequent vertices alternate across the cut. -/
abbrev nearEndPath (length : Nat) : RootedPattern where
  size := length+1
  root := 1
  edge := fun i => (i.castSucc, i.succ)

def nearEndAlpha (l : Nat) : RootedLabeling (nearEndPath l) := by
  let f (i : Fin (l+2)) : Fin (l+2) := ⟨l+1-zigzag (l+1) i.val, by omega⟩
  have w (i : Fin (l+1)) : edgeWeight (fun v => (f v).val) ((nearEndPath l).edge i) = l+1-i.val := by
    have hi := zigzagBound (q := l+1) (i := i.val) (by have : i.val < l+1 := i.isLt; omega)
    have hj := zigzagBound (q := l+1) (i := i.val+1) (by have : i.val < l+1 := i.isLt; omega)
    have h := zigzagWeight (q := l+1) i.isLt
    simp only [edgeWeight, f, Fin.val_castSucc, Fin.val_succ, absDiff] at *
    split <;> split at h <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b eq
    have ha := zigzagBound (q := l+1) (i := a.val) (by have : a.val < l+2 := a.isLt; omega)
    have hb := zigzagBound (q := l+1) (i := b.val) (by have : b.val < l+2 := b.isLt; omega)
    have h := congrArg Fin.val eq
    simp only [f] at h
    exact Fin.ext (zigzagInj (by have : a.val < l+2 := a.isLt; omega : a.val ≤ l+1)
      (by have : b.val < l+2 := b.isLt; omega) (by omega))
  · apply Fin.ext
    change l+1-zigzag (l+1) (1 % (l+2)) = 0
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [zigzag]
  · intro i; rw [w]; have : i.val < l+1 := i.isLt; omega
  · intro i j eq; rw [w, w] at eq
    have : i.val < l+1 := i.isLt; have : j.val < l+1 := j.isLt
    exact Fin.ext (by omega)

theorem near_end_crosses (l : Nat) : CrossesCut (nearEndAlpha l) (l/2) := by
  intro i
  have : i.val < l+1 := i.isLt
  change (l+1-zigzag (l+1) i.val ≤ l/2 ∧ l/2 < l+1-zigzag (l+1) (i.val+1)) ∨
    (l+1-zigzag (l+1) (i.val+1) ≤ l/2 ∧ l/2 < l+1-zigzag (l+1) i.val)
  unfold zigzag
  (repeat' split) <;> omega

/-- For any hub-zero spider, join one unit arm and one arm of arbitrary length. -/
theorem graceful_near_end_join {n : Nat} {T : FinTree n} {P : RootedPattern}
    (G : RootedLabeling P) (hz : P.root = 0) (l : Nat)
    (hT : RealizesPattern T ((nearEndPath l).joinAt P (nearEndPath l).root)) : IsGraceful T :=
  graceful_zero_alpha_join (nearEndAlpha l) G ⟨l/2, by change l/2 < l+2; omega⟩ (near_end_crosses l) hz hT

end GracefulTrees
