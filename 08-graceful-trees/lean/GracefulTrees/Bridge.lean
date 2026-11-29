import GracefulTrees.Amalgamation

namespace GracefulTrees

/-- Connect disjoint copies of A and B by one edge from u to v. Keep the root of A. -/
abbrev RootedPattern.bridge (A B : RootedPattern) (u : Fin (A.size+1)) (v : Fin (B.size+1)) :
    RootedPattern where
  size := A.size+1+B.size
  root := A.root.castAdd (B.size+1)
  edge := Fin.addCases
    (Fin.lastCases (u.castAdd (B.size+1), Fin.natAdd (A.size+1) v) (fun i =>
      ((A.edge i).1.castAdd (B.size+1), (A.edge i).2.castAdd (B.size+1))))
    (fun i => (Fin.natAdd (A.size+1) (B.edge i).1, Fin.natAdd (A.size+1) (B.edge i).2))

private def liftHigh (c m x : Nat) := if x ≤ c then x else x+m

/-- An alpha cut leaves an interval for a second component. When the new bridge
has weight B.size+1, both sets of old edge weights remain distinct and zero
stays at the original root, even if the bridge starts elsewhere. -/
def RootedLabeling.bridge {A B : RootedPattern} (F : RootedLabeling A) (G : RootedLabeling B)
    (c : Fin (A.size+1)) (cut : CrossesCut F c.val) (u : Fin (A.size+1)) (v : Fin (B.size+1))
    (link : absDiff (if (F.label u).val ≤ c.val then (F.label u).val else (F.label u).val+B.size+1) (c.val+1+(G.label v).val)
      = B.size+1) : RootedLabeling (A.bridge B u v) := by
  let l (a : Fin (A.size+1)) : Fin ((A.size+1)+(B.size+1)) :=
    ⟨liftHigh c.val (B.size+1) (F.label a).val, by
      have := (F.label a).isLt; unfold liftHigh; split <;> omega⟩
  let r (b : Fin (B.size+1)) : Fin ((A.size+1)+(B.size+1)) :=
    ⟨c.val+1+(G.label b).val, by have := c.isLt; have := (G.label b).isLt; omega⟩
  let f := Fin.addCases (motive := fun _ => Fin ((A.size+1)+(B.size+1))) l r
  let w := fun e => edgeWeight (fun z => (f z).val) ((A.bridge B u v).edge e)
  let wa := fun i => edgeWeight (fun z => (F.label z).val) (A.edge i)
  let wb := fun i => edgeWeight (fun z => (G.label z).val) (B.edge i)
  have first (i : Fin A.size) : w (i.castSucc.castAdd B.size) = wa i + (B.size+1) := by
    have hi := cut i
    simp only [w, wa, RootedPattern.bridge, edgeWeight, Fin.addCases_left, Fin.lastCases_castSucc,
      f, l, liftHigh, absDiff]
    rcases hi with hi | hi <;> (repeat' split) <;> omega
  have middle : w ((Fin.last A.size).castAdd B.size) = B.size+1 := by
    simpa only [w, RootedPattern.bridge, edgeWeight, f, Fin.addCases_left, Fin.lastCases_last,
      Fin.addCases_right, l, r, liftHigh, Nat.add_assoc] using link
  have last (i : Fin B.size) : w (Fin.natAdd (A.size+1) i) = wb i := by
    simp only [w, wb, RootedPattern.bridge, edgeWeight, f, Fin.addCases_right, r, absDiff]
    split <;> split <;> omega
  have bound (i : Fin B.size) : wb i ≤ B.size := by
    have := (G.label (B.edge i).1).isLt
    have := (G.label (B.edge i).2).isLt
    simp only [wb, edgeWeight, absDiff]
    split <;> omega
  have posA (i : Fin A.size) : 0 < wa i := F.positive i
  have apart (a b) : l a ≠ r b := by
    intro eq
    have h := congrArg Fin.val eq
    have := (G.label b).isLt
    simp only [l, r, liftHigh] at h
    split at h <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b
    induction a using (Fin.addCases (m := A.size+1) (n := B.size+1)) <;>
      induction b using (Fin.addCases (m := A.size+1) (n := B.size+1)) <;>
      simp only [f, Fin.addCases_left, Fin.addCases_right] <;> intro eq
    · rename_i i j
      apply congrArg (Fin.castAdd _)
      apply F.inj
      apply Fin.ext
      have h := congrArg Fin.val eq
      simp only [l, liftHigh] at h
      split at h <;> split at h <;> omega
    · exact False.elim (apart _ _ eq)
    · exact False.elim (apart _ _ eq.symm)
    · apply congrArg (Fin.natAdd _)
      apply G.inj
      apply Fin.ext
      have h := congrArg Fin.val eq
      simp only [r] at h
      omega
  · apply Fin.ext
    simp [f, Fin.addCases_left, l, liftHigh, F.zero]
  · intro i
    change 0 < w i
    induction i using Fin.addCases with
    | left i => induction i using Fin.lastCases <;> first | rw [middle]; omega | rw [first]; omega
    | right i => rw [last]; exact G.positive i
  · intro i j
    change w i = w j → i = j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    case left.left i j =>
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> intro eq
      · rfl
      · rw [first, middle] at eq; rename_i j; have := posA j; omega
      · rw [first, middle] at eq; rename_i i; have := posA i; omega
      · rw [first, first] at eq
        exact congrArg (Fin.castAdd _) (congrArg Fin.castSucc (F.distinct _ _ (by omega : wa _ = wa _)))
    case left.right i j =>
      induction i using Fin.lastCases <;> intro eq <;> rw [last] at eq <;>
        first | rw [middle] at eq; have := bound j; omega | rw [first] at eq; have := bound j; omega
    case right.left i j =>
      induction j using Fin.lastCases <;> intro eq <;> rw [last] at eq <;>
        first | rw [middle] at eq; have := bound i; omega | rw [first] at eq; have := bound i; omega
    case right.right i j =>
      intro eq
      rw [last, last] at eq
      exact congrArg (Fin.natAdd _) (G.distinct _ _ eq)

theorem RootedLabeling.bridge_left_val {A B : RootedPattern} (F : RootedLabeling A) (G : RootedLabeling B)
    (t : Fin (A.size+1)) (C : CrossesCut F t.val) (u : Fin (A.size+1)) (v : Fin (B.size+1))
    (link : absDiff (if (F.label u).val ≤ t.val then (F.label u).val else (F.label u).val+B.size+1)
      (t.val+1+(G.label v).val)=B.size+1) (w : Fin (A.size+1)) :
    ((F.bridge G t C u v link).label (w.castAdd (B.size+1))).val =
      if (F.label w).val≤t.val then (F.label w).val else (F.label w).val+B.size+1 := by
  simp only [RootedLabeling.bridge,Fin.addCases_left,liftHigh]
  rfl

end GracefulTrees
