import GracefulTrees.Pendant

namespace GracefulTrees

/-- Vertices after the hub are numbered three per level, outwards. -/
abbrev threeEqualArms (length : Nat) (root : Fin (3 * length + 1)) : RootedPattern where
  size := 3 * length
  root := root
  edge := fun e => (⟨if e.val < 3 then 0 else e.val - 2, by have := e.isLt; split <;> omega⟩, e.succ)

private def band (l i : Nat) := if i = 0 then 0 else if i = 1 then l else 2*l

private def levelLabel (l i j : Nat) :=
  if j % 2 = 0 then band l i + l - j / 2 else band l (2-i) + j / 2 + 1

private theorem threeCases {i : Nat} (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem levelBounds {l i j : Nat} (hi : i < 3) (hj : j < l) :
    0 < levelLabel l i j ∧ levelLabel l i j ≤ 3*l := by
  rcases threeCases hi with rfl | rfl | rfl <;>
    simp [levelLabel, band] <;> split <;> omega

private theorem levelInj {l i j a b : Nat} (hi : i < 3) (ha : a < 3) (hj : j < l) (hb : b < l)
    (eq : levelLabel l i j = levelLabel l a b) : i = a ∧ j = b := by
  rcases threeCases hi with rfl | rfl | rfl <;>
    rcases threeCases ha with rfl | rfl | rfl <;>
    simp [levelLabel, band] at eq <;> (repeat' split at eq) <;> omega

private def armLabel (l : Nat) (v : Fin (3*l+1)) : Fin (3*l+1) :=
  if h : v.val = 0 then 0 else
    ⟨levelLabel l ((v.val-1)%3) ((v.val-1)/3), by
      have := v.isLt
      have := levelBounds (Nat.mod_lt (v.val-1) (by decide : 0 < 3))
        (show (v.val-1)/3 < l by omega)
      omega⟩

private theorem armInj (l : Nat) (u v : Fin (3*l+1)) (eq : armLabel l u = armLabel l v) : u = v := by
  have hu := u.isLt
  have hv := v.isLt
  have e := congrArg Fin.val eq
  by_cases a : u.val = 0 <;> by_cases b : v.val = 0 <;> simp [armLabel, a, b] at e
  · exact Fin.ext (by omega)
  · have := levelBounds (Nat.mod_lt (v.val-1) (by decide : 0 < 3)) (show (v.val-1)/3 < l by omega)
    omega
  · have := levelBounds (Nat.mod_lt (u.val-1) (by decide : 0 < 3)) (show (u.val-1)/3 < l by omega)
    omega
  · have h := levelInj (Nat.mod_lt _ (by decide : 0 < 3)) (Nat.mod_lt _ (by decide : 0 < 3))
      (show (u.val-1)/3 < l by omega) (show (v.val-1)/3 < l by omega) e
    exact Fin.ext (by omega)

private def armWeight (l i j : Nat) :=
  if j = 0 then band l i + l else
    if i = 0 then l+j else if i = 1 then l-j else 3*l-j

private theorem levelDiff {l i j : Nat} (hi : i < 3) (hj : j < l) (pos : 0 < j) :
    absDiff (levelLabel l i (j-1)) (levelLabel l i j) = armWeight l i j := by
  rcases threeCases hi with rfl | rfl | rfl <;>
    simp [levelLabel, band, armWeight, Nat.ne_of_gt pos, absDiff] <;>
    (repeat' split) <;> omega

private theorem weightFormula {l : Nat} (r : Fin (3*l+1)) (e : Fin (3*l)) :
    edgeWeight (fun v => (armLabel l v).val) ((threeEqualArms l r).edge e) =
      armWeight l (e.val%3) (e.val/3) := by
  have he := e.isLt
  by_cases h : e.val < 3
  · have hdiv : e.val/3 = 0 := by omega
    simp [edgeWeight, armLabel, h, Fin.val_succ, hdiv, armWeight, levelLabel, absDiff]
  · have nz : e.val - 2 ≠ 0 := by omega
    have hm : (e.val-2-1)%3 = e.val%3 := by omega
    have hd : (e.val-2-1)/3 = e.val/3-1 := by omega
    simp [edgeWeight, armLabel, h, nz, Fin.val_succ, hm, hd]
    exact levelDiff (by omega) (by omega) (by omega)

private theorem weightPos {l i j : Nat} (hi : i < 3) (hj : j < l) : 0 < armWeight l i j := by
  rcases threeCases hi with rfl | rfl | rfl <;>
    simp [armWeight, band] <;> split <;> omega

private theorem weightInj {l i j a b : Nat} (hi : i < 3) (ha : a < 3) (hj : j < l) (hb : b < l)
    (eq : armWeight l i j = armWeight l a b) : i = a ∧ j = b := by
  rcases threeCases hi with rfl | rfl | rfl <;>
    rcases threeCases ha with rfl | rfl | rfl <;>
    simp [armWeight, band] at eq <;> (repeat' split at eq) <;> omega

private def armCertificate {l : Nat} (r : Fin (3*l+1)) (hz : armLabel l r = 0) :
    RootedLabeling (threeEqualArms l r) where
  label := armLabel l
  zero := hz
  inj := armInj l
  positive := fun i => by rw [weightFormula]; exact weightPos (by omega) (by have : i.val < 3*l := i.isLt; omega)
  distinct := fun i j eq => by
    rw [weightFormula, weightFormula] at eq
    have := weightInj (Nat.mod_lt _ (by decide : 0 < 3)) (Nat.mod_lt _ (by decide : 0 < 3))
      (show i.val/3 < l by have : i.val < 3*l := i.isLt; omega) (show j.val/3 < l by have : j.val < 3*l := j.isLt; omega) eq
    exact Fin.ext (by omega)

/-- A hub-zero certificate for three equal arms of any common length. -/
def three_equal_arm_hub_zero (l : Nat) : RootedLabeling (threeEqualArms l 0) :=
  armCertificate 0 (by simp [armLabel])

end GracefulTrees
