import GracefulTrees.Defs

namespace GracefulTrees

/-- A rooted edge pattern on vertices numbered from zero to the edge count. -/
structure RootedPattern where
  size : Nat
  edge : Fin size → Fin (size + 1) × Fin (size + 1)
  root : Fin (size + 1)

/-- A graceful labeling with zero at the root. -/
structure RootedLabeling (P : RootedPattern) where
  label : Fin (P.size + 1) → Fin (P.size + 1)
  inj : ∀ a b, label a = label b → a = b
  zero : label P.root = 0
  positive : ∀ i, 0 < edgeWeight (fun x => (label x).val) (P.edge i)
  distinct : ∀ i j, edgeWeight (fun x => (label x).val) (P.edge i) =
    edgeWeight (fun x => (label x).val) (P.edge j) → i = j

/-- Attach one leaf and designate the new leaf as root. -/
abbrev RootedPattern.addLeaf (P : RootedPattern) : RootedPattern where
  size := P.size + 1
  root := Fin.last (P.size + 1)
  edge := Fin.lastCases (P.root.castSucc, Fin.last (P.size + 1))
    (fun i => ((P.edge i).1.castSucc, (P.edge i).2.castSucc))

private theorem reflectedDiff {a b n : Nat} (ha : a < n) (hb : b < n) :
    absDiff (n - a) (n - b) = absDiff a b := by
  unfold absDiff
  split <;> split <;> omega

/-- Reflect the old labels about the new maximum and put zero on the new leaf. -/
def RootedLabeling.addLeaf {P : RootedPattern} (L : RootedLabeling P) :
    RootedLabeling P.addLeaf := by
  let n := P.size + 1
  let f : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0
    (fun v => ⟨n - (L.label v).val, by omega⟩)
  have old (v : Fin n) : (f v.castSucc).val = n - (L.label v).val := by simp [f]
  have last : (f (Fin.last n)).val = 0 := by simp [f]
  have oldWeight (i : Fin P.size) :
      edgeWeight (fun x => (f x).val) (P.addLeaf.edge i.castSucc) =
      edgeWeight (fun x => (L.label x).val) (P.edge i) := by
    simp only [Fin.lastCases_castSucc, edgeWeight, old]
    exact reflectedDiff (L.label _).isLt (L.label _).isLt
  have newWeight :
      edgeWeight (fun x => (f x).val) (P.addLeaf.edge (Fin.last P.size)) = n := by
    simp [edgeWeight, old, last, L.zero, absDiff, n]
  have small (i : Fin P.size) : edgeWeight (fun x => (L.label x).val) (P.edge i) < n := by
    have := (L.label (P.edge i).1).isLt
    have := (L.label (P.edge i).2).isLt
    simp only [edgeWeight, absDiff]
    split <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b eq
    have h := congrArg Fin.val eq
    change f a = f b at eq
    change (f a).val = (f b).val at h
    clear eq
    revert h
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> intro h
    · rfl
    · rename_i b
      rw [last, old] at h
      have := (L.label b).isLt
      omega
    · rename_i a
      rw [old, last] at h
      have := (L.label a).isLt
      omega
    · rw [old, old] at h
      rename_i a b
      have ha := (L.label a).isLt
      have hb := (L.label b).isLt
      have e : (L.label a).val = (L.label b).val := by omega
      exact congrArg Fin.castSucc (L.inj _ _ (Fin.ext e))
  · change f (Fin.last n) = 0
    exact Fin.ext last
  · intro i
    induction i using Fin.lastCases with
    | last => rw [newWeight]; exact Nat.zero_lt_succ _
    | cast i => rw [oldWeight]; exact L.positive i
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> intro h
    · rfl
    · rw [newWeight, oldWeight] at h
      rename_i t
      have := small t
      omega
    · rw [oldWeight, newWeight] at h
      rename_i t
      have := small t
      omega
    · rw [oldWeight, oldWeight] at h
      exact congrArg Fin.castSucc (L.distinct _ _ h)

/-- Add a pendant path of the specified length at the original root. -/
def RootedPattern.addPath (P : RootedPattern) : Nat → RootedPattern
  | 0 => P
  | k + 1 => (P.addPath k).addLeaf

def RootedLabeling.addPath {P : RootedPattern} (L : RootedLabeling P) :
    (k : Nat) → RootedLabeling (P.addPath k)
  | 0 => L
  | k + 1 => (L.addPath k).addLeaf

/-- A numbering of a frozen tree matching the pattern's undirected edges. -/
def RealizesPattern {n : Nat} (T : FinTree n) (P : RootedPattern) : Prop :=
  n = P.size + 1 ∧ ∃ idx : Fin n → Fin (P.size + 1),
    (∀ a b, idx a = idx b → a = b) ∧
    ∀ e ∈ T.edges, ∃ i, (idx e.1, idx e.2) = P.edge i ∨ (idx e.2, idx e.1) = P.edge i

private theorem ordered {n : Nat} {T : FinTree n} {e : Fin n × Fin n} (h : e ∈ T.edges) :
    e.1.val < e.2.val := by
  simp only [FinTree.edges, edgeList, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨u, _, v, ⟨_, hv⟩, rfl⟩ := h
  simpa using (Bool.and_eq_true_iff.mp hv).1

private theorem diffComm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

theorem graceful_of_realizesPattern {n : Nat} {T : FinTree n} {P : RootedPattern}
    (L : RootedLabeling P) (h : RealizesPattern T P) : IsGraceful T := by
  obtain ⟨hn, idx, inj, cover⟩ := h
  let f := fun x => (L.label (idx x)).val
  have weight (e : Fin n × Fin n) (i : Fin P.size)
      (he : (idx e.1, idx e.2) = P.edge i ∨ (idx e.2, idx e.1) = P.edge i) :
      edgeWeight f e = edgeWeight (fun x => (L.label x).val) (P.edge i) := by
    rcases he with he | he <;> rw [← he]
    · rfl
    · exact diffComm _ _
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro v
    have := (L.label (idx v)).isLt
    dsimp [f]
    omega
  · intro u v eq
    exact inj _ _ (L.inj _ _ (Fin.ext eq))
  · intro e he
    obtain ⟨i, hi⟩ := cover e he
    refine ⟨weight e i hi ▸ L.positive i, ?_⟩
    have := (L.label (idx e.1)).isLt
    have := (L.label (idx e.2)).isLt
    unfold edgeWeight absDiff
    dsimp [f]
    split <;> omega
  · intro e d he hd eq
    obtain ⟨i, hi⟩ := cover e he
    obtain ⟨j, hj⟩ := cover d hd
    have ij := L.distinct _ _ ((weight e i hi).symm.trans (eq.trans (weight d j hj)))
    subst j
    have ho := ordered he
    have hd' := ordered hd
    rcases hi with hi | hi <;> rcases hj with hj | hj
    all_goals
      have eqp := hi.trans hj.symm
      have h₁ := inj _ _ (congrArg Prod.fst eqp)
      have h₂ := inj _ _ (congrArg Prod.snd eqp)
      first | exact Prod.ext h₁ h₂ | exact Prod.ext h₂ h₁ | omega

theorem graceful_pendant_extension {n : Nat} {T : FinTree n} {P : RootedPattern}
    (L : RootedLabeling P) (k : Nat) (h : RealizesPattern T (P.addPath k)) : IsGraceful T :=
  graceful_of_realizesPattern (L.addPath k) h

end GracefulTrees
