import InducibilityP4.Defs

namespace InducibilityP4.HostCover

/-- A relabeling, its inverse, and the option to complement all off-diagonal edges. -/
structure Relabeling (n : Nat) where
  forward : Fin n → Fin n
  backward : Fin n → Fin n
  flip : Bool

/-- These finite tests certify a graph isomorphism or a complement isomorphism. -/
def Valid {n : Nat} (G H : FinGraph n) (s : Relabeling n) : Prop :=
  (∀ x, s.backward (s.forward x) = x) ∧ (∀ y, s.forward (s.backward y) = y) ∧
  ∀ x y, x ≠ y → H.adj (s.forward x) (s.forward y) = (s.flip ^^ G.adj x y)

instance {n : Nat} (G H : FinGraph n) (s : Relabeling n) : Decidable (Valid G H s) := by
  unfold Valid
  infer_instance

def Equivalent {n : Nat} (G H : FinGraph n) : Prop := ∃ s, Valid G H s

theorem equivalent_trans {n : Nat} {G H K : FinGraph n} (h : Equivalent G H)
    (h' : Equivalent H K) : Equivalent G K := by
  obtain ⟨s, sl, sr, se⟩ := h
  obtain ⟨t, tl, tr, te⟩ := h'
  refine ⟨⟨fun x => t.forward (s.forward x), fun x => s.backward (t.backward x),
    t.flip ^^ s.flip⟩, ?_, ?_, ?_⟩
  · intro x
    exact (congrArg s.backward (tl (s.forward x))).trans (sl x)
  · intro x
    exact (congrArg t.forward (sr (t.backward x))).trans (tr x)
  · intro x y hxy
    have hne : s.forward x ≠ s.forward y := fun heq =>
      hxy ((sl x).symm.trans ((congrArg s.backward heq).trans (sl y)))
    change K.adj (t.forward (s.forward x)) (t.forward (s.forward y)) = _
    rw [te _ _ hne, se _ _ hxy]
    exact (Bool.xor_assoc _ _ _).symm

/-- Remove the vertex with index n. -/
def deleteLast {n : Nat} (G : FinGraph (n+1)) : FinGraph n where
  adj i j := G.adj i.castSucc j.castSucc
  irrefl i := G.irrefl i.castSucc
  symm i j := G.symm i.castSucc j.castSucc

/-- Add a vertex at the last index. Bit i specifies whether it touches vertex i. -/
def extend {n : Nat} (G : FinGraph n) (mask : Fin (2^n)) : FinGraph (n+1) where
  adj x y := Fin.lastCases
    (Fin.lastCases false (fun j => mask.val.testBit j.val) y)
    (fun i => Fin.lastCases (mask.val.testBit i.val) (G.adj i) y) x
  irrefl x := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [G.irrefl]
  symm x y := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;>
      refine Fin.lastCases ?_ (fun j => ?_) y <;> simp [G.symm]

private theorem mask_from_bits {n : Nat} (f : Fin n → Bool) :
    ∃ mask : Fin (2^n), ∀ i, mask.val.testBit i.val = f i := by
  let v := BitVec.ofBoolListLE (List.ofFn f)
  refine ⟨(v.cast (List.length_ofFn (f := f))).toFin, ?_⟩
  intro i
  change (v.cast _).getLsbD i.val = _
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, i.isLt]

private def liftMap {n : Nat} (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

private theorem lift_inverse {n : Nat} {f g : Fin n → Fin n} (h : ∀ x, g (f x) = x)
    (x : Fin (n+1)) : liftMap g (liftMap f x) = x := by
  refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [liftMap, h]

/-- Relabel the graph left by deletion and transport the last vertex's neighbors to that
representative. Complementing the deleted graph also complements the incident edges. -/
theorem equivalent_extension {n : Nat} (G : FinGraph (n+1)) (H : FinGraph n)
    (h : Equivalent (deleteLast G) H) : ∃ mask, Equivalent G (extend H mask) := by
  obtain ⟨s, sl, sr, se⟩ := h
  obtain ⟨mask, hm⟩ := mask_from_bits (fun i => s.flip ^^ G.adj (s.backward i).castSucc (Fin.last n))
  refine ⟨mask, ⟨liftMap s.forward, liftMap s.backward, s.flip⟩,
    lift_inverse sl, lift_inverse sr, ?_⟩
  intro x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · intro y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · intro hf
      exact False.elim (hf rfl)
    · intro _
      simp [liftMap, extend, hm, sl, G.symm (Fin.last n)]
  · intro y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · intro _
      simp [liftMap, extend, hm, sl]
    · intro hne
      have hij : i ≠ j := fun heq => hne (congrArg Fin.castSucc heq)
      simpa [liftMap, extend, deleteLast] using se _ _ hij

/-- Every graph on n vertices is represented up to relabeling and complementation. -/
def Covers {n : Nat} (hosts : List (FinGraph n)) : Prop :=
  ∀ G : FinGraph n, ∃ i : Fin hosts.length, Equivalent G hosts[i]

theorem covers_zero (hosts : List (FinGraph 0)) (i : Fin hosts.length) : Covers hosts := by
  intro G
  exact ⟨i, ⟨id, id, false⟩, fun _ => rfl, fun _ => rfl, fun x => Fin.elim0 x⟩

/-- Checking all one-vertex extensions suffices to prove the larger catalogue complete. -/
theorem covers_succ {n : Nat} {old : List (FinGraph n)} {new : List (FinGraph (n+1))}
    (prev : Covers old)
    (step : ∀ i : Fin old.length, ∀ mask : Fin (2^n),
      ∃ j : Fin new.length, Equivalent (extend old[i] mask) new[j]) : Covers new := by
  intro G
  obtain ⟨i, hi⟩ := prev (deleteLast G)
  obtain ⟨mask, hmask⟩ := equivalent_extension G old[i] hi
  obtain ⟨j, hj⟩ := step i mask
  exact ⟨j, equivalent_trans hmask hj⟩

/-- A generator supplies a target index and a relabeling for each extension.
Each individual validity check is decidable on finite vertex sets. -/
theorem covers_succ_checked {n : Nat} {old : List (FinGraph n)} {new : List (FinGraph (n+1))}
    (prev : Covers old)
    (witness : Fin old.length → Fin (2^n) → Fin new.length × Relabeling (n+1))
    (checked : ∀ i mask, decide (Valid (extend old[i] mask) new[(witness i mask).1]
      (witness i mask).2) = true) : Covers new := by
  apply covers_succ prev
  intro i mask
  exact ⟨(witness i mask).1, (witness i mask).2, of_decide_eq_true (checked i mask)⟩

/-- Transfer an invariant host inequality from a complete catalogue to arbitrary graphs. -/
theorem of_catalogue {n : Nat} {hosts : List (FinGraph n)} (cover : Covers hosts)
    (P : FinGraph n → Prop) (invariant : ∀ G H, Equivalent G H → P H → P G)
    (checked : ∀ i : Fin hosts.length, P hosts[i]) (G : FinGraph n) : P G := by
  obtain ⟨i, hi⟩ := cover G
  exact invariant _ _ hi (checked i)

end InducibilityP4.HostCover
