import GracefulTrees.Bridge
import GracefulTrees.Pendant

namespace GracefulTrees

/-- The designated attachment carries label one. Record the zero vertex
separately so the labeling can also be used in the rooted join constructions. -/
structure TipOne (P : RootedPattern) where
  zeroVertex : Fin (P.size+1)
  graceful : RootedLabeling { P with root := zeroVertex }
  one : (graceful.label P.root).val = 1

private def raised (q x : Nat) := q+2-x

/-- Grow three edges from label one. The old labels are reflected into
2,...,q+2. The new path visits 0,q+3,1, in this order. -/
def TipOne.extendThree {P : RootedPattern} (H : TipOne P) : TipOne (P.addPath 3) := by
  let q := P.size
  let f (v : Fin (q+4)) : Fin (q+4) :=
    if h : v.val ≤ q then
      ⟨raised q (H.graceful.label (⟨v.val, by omega⟩ : Fin (q+1))).val, by unfold raised; omega⟩
    else ⟨if v.val = q+1 then 0 else if v.val = q+2 then q+3 else 1, by (repeat' split) <;> omega⟩
  let embed (v : Fin (q+1)) := v.castSucc.castSucc.castSucc
  have old (v : Fin (q+1)) : (f (embed v)).val = raised q (H.graceful.label v).val := by
    simp [embed, f, Nat.le_of_lt_succ v.isLt]
  have injective (a b : Fin (q+4)) (eq : f a = f b) : a = b := by
    have h := congrArg Fin.val eq
    have ha := a.isLt
    have hb := b.isLt
    by_cases i : a.val ≤ q <;> by_cases j : b.val ≤ q <;> simp only [f, i, j, ↓reduceDIte, raised] at h
    · let x : Fin (q+1) := ⟨a.val, by omega⟩
      let y : Fin (q+1) := ⟨b.val, by omega⟩
      have hx : (H.graceful.label x).val ≤ q := Nat.le_of_lt_succ (H.graceful.label x).isLt
      have hy : (H.graceful.label y).val ≤ q := Nat.le_of_lt_succ (H.graceful.label y).isLt
      change q+2-(H.graceful.label x).val = q+2-(H.graceful.label y).val at h
      have he := congrArg Fin.val (H.graceful.inj x y (Fin.ext (by omega)))
      exact Fin.ext he
    · have hx : (H.graceful.label (⟨a.val, by omega⟩ : Fin (q+1))).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
      (repeat' split at h) <;> omega
    · have hy : (H.graceful.label (⟨b.val, by omega⟩ : Fin (q+1))).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
      (repeat' split at h) <;> omega
    · apply Fin.ext
      (repeat' split at h) <;> omega
  let w (i : Fin (q+3)) := edgeWeight (fun v => (f v).val) ((P.addPath 3).edge i)
  let oldW (i : Fin q) := edgeWeight (fun v => (H.graceful.label v).val) (P.edge i)
  have bound (i : Fin q) : oldW i ≤ q := by
    have h₁ : (H.graceful.label (P.edge i).1).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
    have h₂ : (H.graceful.label (P.edge i).2).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
    simp only [oldW, edgeWeight, absDiff]; split <;> omega
  have oldWgt (i : Fin q) : w (i.castSucc.castSucc.castSucc) = oldW i := by
    simp only [w, q, RootedPattern.addPath, RootedPattern.addLeaf, Fin.lastCases_castSucc, edgeWeight]
    change absDiff (f (embed (P.edge i).1)).val (f (embed (P.edge i).2)).val = _
    rw [old, old]
    have h₁ : (H.graceful.label (P.edge i).1).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
    have h₂ : (H.graceful.label (P.edge i).2).val ≤ q := Nat.le_of_lt_succ (Fin.isLt _)
    have reflect (x y : Nat) (hx : x ≤ q) (hy : y ≤ q) :
        absDiff (raised q x) (raised q y) = absDiff x y := by
      unfold raised absDiff
      split <;> split <;> omega
    exact reflect _ _ h₁ h₂
  have tip (j : Fin (q+4)) (hj : q < j.val) :
      (f j).val = if j.val = q+1 then 0 else if j.val = q+2 then q+3 else 1 := by
    simp [f, Nat.not_le.mpr hj]
  have new₁ : w ((Fin.last q).castSucc.castSucc) = q+1 := by
    simp only [w, q, RootedPattern.addPath, RootedPattern.addLeaf, Fin.lastCases_castSucc, Fin.lastCases_last, edgeWeight]
    change absDiff (f (embed P.root)).val (f ((Fin.last (q+1)).castSucc.castSucc)).val = _
    rw [old, H.one, tip _ (by simp)]
    simp [absDiff, raised, q]
  have new₂ : w ((Fin.last (q+1)).castSucc) = q+3 := by
    simp only [w, q, RootedPattern.addPath, RootedPattern.addLeaf, Fin.lastCases_castSucc, Fin.lastCases_last, edgeWeight]
    change absDiff (f ((Fin.last (q+1)).castSucc.castSucc)).val
      (f ((Fin.last (q+2)).castSucc)).val = _
    rw [tip _ (by simp), tip _ (by simp <;> omega)]
    simp [absDiff, q]
  have new₃ : w (Fin.last (q+2)) = q+2 := by
    simp only [w, q, RootedPattern.addPath, RootedPattern.addLeaf, Fin.lastCases_last, edgeWeight]
    change absDiff (f ((Fin.last (q+2)).castSucc)).val (f (Fin.last (q+3))).val = _
    rw [tip _ (by simp <;> omega), tip _ (by simp <;> omega)]
    simp [absDiff, q]
  let z := (Fin.last (q+1)).castSucc.castSucc
  refine ⟨z, ⟨f, injective, ?_, ?_, ?_⟩, ?_⟩
  · apply Fin.ext; change (f z).val = 0
    rw [tip _ (by simp [z])]; simp [z]
  · change ∀ i : Fin (q+3), 0 < w i
    intro i
    induction i using Fin.lastCases with
    | last => rw [new₃]; omega
    | cast i =>
      induction i using Fin.lastCases with
      | last => rw [new₂]; omega
      | cast i =>
        induction i using Fin.lastCases with
        | last => rw [new₁]; omega
        | cast i => rw [oldWgt]; exact H.graceful.positive i
  · intro i j
    change w i = w j → i = j
    have cases (e : Fin (q+3)) :
        (∃ a : Fin q, e = a.castSucc.castSucc.castSucc) ∨
        e = (Fin.last q).castSucc.castSucc ∨ e = (Fin.last (q+1)).castSucc ∨ e = Fin.last (q+2) := by
      induction e using Fin.lastCases with
      | last => exact Or.inr (Or.inr (Or.inr rfl))
      | cast e =>
        induction e using Fin.lastCases with
        | last => exact Or.inr (Or.inr (Or.inl rfl))
        | cast e =>
          induction e using Fin.lastCases with
          | last => exact Or.inr (Or.inl rfl)
          | cast a => exact Or.inl ⟨a, rfl⟩
    rcases cases i with ⟨a, rfl⟩ | rfl | rfl | rfl <;>
      rcases cases j with ⟨b, rfl⟩ | rfl | rfl | rfl <;> intro h
    all_goals simp only [oldWgt, new₁, new₂, new₃] at h
    all_goals first
      | rfl
      | exact congrArg (fun e : Fin q => e.castSucc.castSucc.castSucc) (H.graceful.distinct _ _ h)
      | have := bound a; omega
      | have := bound b; omega
      | omega
  · change (f (Fin.last (q+3))).val = 1
    rw [tip _ (by simp <;> omega)]; simp

end GracefulTrees
