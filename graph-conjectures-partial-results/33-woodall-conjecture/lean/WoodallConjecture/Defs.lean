namespace WoodallConjecture

/-!
# Frozen Definitions for Woodall's Conjecture (1978)

DO NOT MODIFY THIS FILE.
-/

/-- A finite directed multigraph on `Fin n` with `m` labeled arcs `a ↦ (src a, dst a)`. -/
structure FinMultiDigraph (n m : Nat) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

/-- `S : Fin n → Bool` induces a nonempty directed cut (dicut) `δ⁺(S)` in `D`:
at least one arc leaves `S` and no arc enters `S`. -/
def FinMultiDigraph.IsDicutSet {n m : Nat} (D : FinMultiDigraph n m) (S : Fin n → Bool) : Prop :=
  (∃ a : Fin m, S (D.src a) = true ∧ S (D.dst a) = false) ∧
  (∀ a : Fin m, ¬(S (D.src a) = false ∧ S (D.dst a) = true))

/-- Number of arcs in the dicut `δ⁺(S)`. -/
def FinMultiDigraph.dicutSize {n m : Nat} (D : FinMultiDigraph n m) (S : Fin n → Bool) : Nat :=
  ((List.finRange m).filter (fun a => S (D.src a) && !S (D.dst a))).length

/-- Every dicut of `D` has at least `k` arcs. -/
def FinMultiDigraph.MinDicutAtLeast {n m : Nat} (D : FinMultiDigraph n m) (k : Nat) : Prop :=
  ∀ S : Fin n → Bool, D.IsDicutSet S → k ≤ D.dicutSize S

/-- An arc subset `J : Fin m → Bool` is a dijoin iff it intersects every dicut of `D`. -/
def FinMultiDigraph.IsDijoin {n m : Nat} (D : FinMultiDigraph n m) (J : Fin m → Bool) : Prop :=
  ∀ S : Fin n → Bool, D.IsDicutSet S →
    ∃ a : Fin m, J a = true ∧ S (D.src a) = true ∧ S (D.dst a) = false

/-- `D` admits `k` pairwise arc-disjoint dijoins. -/
def FinMultiDigraph.HasDisjointDijoins {n m : Nat} (D : FinMultiDigraph n m) (k : Nat) : Prop :=
  ∃ J : Fin k → Fin m → Bool,
    (∀ i : Fin k, D.IsDijoin (J i)) ∧
    (∀ i j : Fin k, ∀ a : Fin m, i ≠ j → J i a = true → J j a = false)

/-- A finite simple directed graph (no parallel arcs, no self-loops) on `Fin n`. -/
structure FinSimpleDigraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u, adj u u = false

/-- `S` induces a nonempty dicut in simple digraph `D`. -/
def FinSimpleDigraph.IsDicutSet {n : Nat} (D : FinSimpleDigraph n) (S : Fin n → Bool) : Prop :=
  (∃ u v : Fin n, D.adj u v = true ∧ S u = true ∧ S v = false) ∧
  (∀ u v : Fin n, D.adj u v = true → ¬(S u = false ∧ S v = true))

/-- Number of arcs leaving `S` in simple digraph `D`. -/
def FinSimpleDigraph.dicutSize {n : Nat} (D : FinSimpleDigraph n) (S : Fin n → Bool) : Nat :=
  ((List.finRange n).map fun u =>
    if S u then ((List.finRange n).filter (fun v => D.adj u v && !S v)).length else 0).sum

/-- Every dicut of simple digraph `D` has at least `k` arcs. -/
def FinSimpleDigraph.MinDicutAtLeast {n : Nat} (D : FinSimpleDigraph n) (k : Nat) : Prop :=
  ∀ S : Fin n → Bool, D.IsDicutSet S → k ≤ D.dicutSize S

/-- An arc subset `J` of simple digraph `D` is a dijoin iff it uses only arcs of `D`
and intersects every dicut of `D`. -/
def FinSimpleDigraph.IsDijoin {n : Nat} (D : FinSimpleDigraph n) (J : Fin n → Fin n → Bool) : Prop :=
  (∀ u v : Fin n, J u v = true → D.adj u v = true) ∧
  (∀ S : Fin n → Bool, D.IsDicutSet S →
    ∃ u v : Fin n, J u v = true ∧ S u = true ∧ S v = false)

/-- Simple digraph `D` admits `k` pairwise arc-disjoint dijoins. -/
def FinSimpleDigraph.HasDisjointDijoins {n : Nat} (D : FinSimpleDigraph n) (k : Nat) : Prop :=
  ∃ J : Fin k → Fin n → Fin n → Bool,
    (∀ i : Fin k, D.IsDijoin (J i)) ∧
    (∀ i j : Fin k, ∀ u v : Fin n, i ≠ j → J i u v = true → J j u v = false)

end WoodallConjecture
