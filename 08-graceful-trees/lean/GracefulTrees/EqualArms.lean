import GracefulTrees.Pendant

namespace GracefulTrees

/-- Vertices after the hub are numbered four per level, outwards. -/
abbrev fourEqualArms (length : Nat) (root : Fin (4 * length + 1)) : RootedPattern where
  size := 4 * length
  root := root
  edge := fun e => (⟨if e.val < 4 then 0 else e.val - 3, by have := e.isLt; split <;> omega⟩, e.succ)

private def band (l i : Nat) := if i = 0 then 0 else if i = 1 then l else if i = 2 then 2*l else 3*l

private def levelLabel (l i j : Nat) :=
  if j % 2 = 0 then band l i + l - j / 2 else band l (3-i) + j / 2 + 1

private theorem fourCases {i : Nat} (hi : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem levelBounds {l i j : Nat} (hi : i < 4) (hj : j < l) :
    0 < levelLabel l i j ∧ levelLabel l i j ≤ 4*l := by
  rcases fourCases hi with rfl | rfl | rfl | rfl <;>
    simp [levelLabel, band] <;> split <;> omega

private theorem levelInj {l i j a b : Nat} (hi : i < 4) (ha : a < 4) (hj : j < l) (hb : b < l)
    (eq : levelLabel l i j = levelLabel l a b) : i = a ∧ j = b := by
  rcases fourCases hi with rfl | rfl | rfl | rfl <;>
    rcases fourCases ha with rfl | rfl | rfl | rfl <;>
    simp [levelLabel, band] at eq <;> (repeat' split at eq) <;> omega

private def armLabel (l : Nat) (v : Fin (4*l+1)) : Fin (4*l+1) :=
  if h : v.val = 0 then 0 else
    ⟨levelLabel l ((v.val-1)%4) ((v.val-1)/4), by
      have := v.isLt
      have := levelBounds (Nat.mod_lt (v.val-1) (by decide : 0 < 4))
        (show (v.val-1)/4 < l by omega)
      omega⟩

private theorem armInj (l : Nat) (u v : Fin (4*l+1)) (eq : armLabel l u = armLabel l v) : u = v := by
  have hu := u.isLt
  have hv := v.isLt
  have e := congrArg Fin.val eq
  by_cases a : u.val = 0 <;> by_cases b : v.val = 0 <;> simp [armLabel, a, b] at e
  · exact Fin.ext (by omega)
  · have := levelBounds (Nat.mod_lt (v.val-1) (by decide : 0 < 4)) (show (v.val-1)/4 < l by omega)
    omega
  · have := levelBounds (Nat.mod_lt (u.val-1) (by decide : 0 < 4)) (show (u.val-1)/4 < l by omega)
    omega
  · have h := levelInj (Nat.mod_lt _ (by decide : 0 < 4)) (Nat.mod_lt _ (by decide : 0 < 4))
      (show (u.val-1)/4 < l by omega) (show (v.val-1)/4 < l by omega) e
    exact Fin.ext (by omega)

private def armWeight (l i j : Nat) :=
  if j = 0 then band l i + l else
    if i = 0 then 2*l+j else if i = 1 then j else if i = 2 then 2*l-j else 4*l-j

private theorem levelDiff {l i j : Nat} (hi : i < 4) (hj : j < l) (pos : 0 < j) :
    absDiff (levelLabel l i (j-1)) (levelLabel l i j) = armWeight l i j := by
  rcases fourCases hi with rfl | rfl | rfl | rfl <;>
    simp [levelLabel, band, armWeight, Nat.ne_of_gt pos, absDiff] <;>
    (repeat' split) <;> omega

private theorem weightFormula {l : Nat} (r : Fin (4*l+1)) (e : Fin (4*l)) :
    edgeWeight (fun v => (armLabel l v).val) ((fourEqualArms l r).edge e) =
      armWeight l (e.val%4) (e.val/4) := by
  have he := e.isLt
  by_cases h : e.val < 4
  · have hdiv : e.val/4 = 0 := by omega
    simp [edgeWeight, armLabel, h, Fin.val_succ, hdiv, armWeight, levelLabel, absDiff]
  · have nz : e.val - 3 ≠ 0 := by omega
    have hm : (e.val-3-1)%4 = e.val%4 := by omega
    have hd : (e.val-3-1)/4 = e.val/4-1 := by omega
    simp [edgeWeight, armLabel, h, nz, Fin.val_succ, hm, hd]
    exact levelDiff (by omega) (by omega) (by omega)

private theorem weightPos {l i j : Nat} (hi : i < 4) (hj : j < l) : 0 < armWeight l i j := by
  rcases fourCases hi with rfl | rfl | rfl | rfl <;>
    simp [armWeight, band] <;> split <;> omega

private theorem weightInj {l i j a b : Nat} (hi : i < 4) (ha : a < 4) (hj : j < l) (hb : b < l)
    (eq : armWeight l i j = armWeight l a b) : i = a ∧ j = b := by
  rcases fourCases hi with rfl | rfl | rfl | rfl <;>
    rcases fourCases ha with rfl | rfl | rfl | rfl <;>
    simp [armWeight, band] at eq <;> (repeat' split at eq) <;> omega

private def armCertificate {l : Nat} (r : Fin (4*l+1)) (hz : armLabel l r = 0) :
    RootedLabeling (fourEqualArms l r) where
  label := armLabel l
  zero := hz
  inj := armInj l
  positive := fun i => by rw [weightFormula]; exact weightPos (by omega) (by have : i.val < 4*l := i.isLt; omega)
  distinct := fun i j eq => by
    rw [weightFormula, weightFormula] at eq
    have := weightInj (Nat.mod_lt _ (by decide : 0 < 4)) (Nat.mod_lt _ (by decide : 0 < 4))
      (show i.val/4 < l by have : i.val < 4*l := i.isLt; omega) (show j.val/4 < l by have : j.val < 4*l := j.isLt; omega) eq
    exact Fin.ext (by omega)

/-- The four common arm lengths and the fifth arm length may grow independently. -/
theorem graceful_four_equal_arms_and_path {n : Nat} {T : FinTree n} (l k : Nat)
    (hT : RealizesPattern T ((fourEqualArms l 0).addPath k)) : IsGraceful T :=
  graceful_pendant_extension (armCertificate 0 (by simp [armLabel])) k hT

/-- Reflect all labels so that a former maximum becomes the new zero. -/
def RootedLabeling.atMaximum {P : RootedPattern} (L : RootedLabeling P)
    (v : Fin (P.size + 1)) (hv : (L.label v).val = P.size) :
    RootedLabeling { P with root := v } := by
  let f := fun x => (L.label x).rev
  have same (i : Fin P.size) : edgeWeight (fun x => (f x).val) (P.edge i) =
      edgeWeight (fun x => (L.label x).val) (P.edge i) := by
    have := (L.label (P.edge i).1).isLt
    have := (L.label (P.edge i).2).isLt
    simp only [edgeWeight, absDiff, f, Fin.rev]
    split <;> split <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b eq
    exact L.inj _ _ (by simpa [f] using congrArg Fin.rev eq)
  · apply Fin.ext
    simp [f, Fin.rev, hv]
  · intro i
    exact (same i) ▸ L.positive i
  · intro i j eq
    exact L.distinct _ _ ((same i).symm.trans (eq.trans (same j)))

/-- Attach the new path one edge away from the hub. For common arm length
at least two and a nonempty extension this has hubs of degree four and three. -/
theorem graceful_equal_arms_neighbor_extension {n : Nat} {T : FinTree n}
    (l k : Nat) (hl : 0 < l)
    (hT : RealizesPattern T ((fourEqualArms l ⟨4, by omega⟩).addPath k)) : IsGraceful T := by
  let v : Fin (4*l+1) := ⟨4, by omega⟩
  let L := armCertificate (l := l) 0 (by simp [armLabel])
  have hv : (L.label v).val = 4*l := by
    change (armLabel l v).val = 4*l
    simp [v, armLabel, levelLabel, band]
    omega
  exact graceful_pendant_extension (L.atMaximum v hv) k hT

end GracefulTrees
