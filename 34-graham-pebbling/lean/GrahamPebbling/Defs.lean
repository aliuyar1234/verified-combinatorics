namespace GrahamPebbling

/-!
# Frozen Definitions for Graham's Pebbling Conjecture (1989)

DO NOT MODIFY THIS FILE.
-/

/-- A finite simple graph on `Fin n`, represented by a symmetric loopless adjacency function. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Graph reachability (existence of a walk from `u` to `v`). -/
inductive FinGraph.Reachable {n : Nat} (G : FinGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : G.Reachable u u
  | step {u v w : Fin n} : G.adj u v = true → G.Reachable v w → G.Reachable u w

/-- `G` is connected: every pair of vertices is joined by a walk. -/
def FinGraph.Connected {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, G.Reachable u v

/-- Cartesian product `G □ H` on `Fin (n * m)`, encoding `(u, v)` as `u * m + v`. -/
def FinGraph.cartesianProd {n m : Nat} (G : FinGraph n) (H : FinGraph m) : FinGraph (n * m) where
  adj x y :=
    if hm : 0 < m then
      let ux : Fin n := ⟨x.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm n m))⟩
      let vx : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
      let uy : Fin n := ⟨y.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm n m))⟩
      let vy : Fin m := ⟨y.val % m, Nat.mod_lt _ hm⟩
      (decide (ux = uy) && H.adj vx vy) || (decide (vx = vy) && G.adj ux uy)
    else
      false
  symm x y := by
    by_cases hm : 0 < m
    · simp only [hm, dite_true]
      rw [H.symm, G.symm]
      by_cases h1 : x.val / m = y.val / m <;> by_cases h2 : x.val % m = y.val % m
      · simp [h1, h2]
      · simp [Fin.ext_iff, h1, h2, Ne.symm h2]
      · simp [Fin.ext_iff, h1, h2, Ne.symm h1]
      · simp [Fin.ext_iff, h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [hm]
  loopless x := by
    by_cases hm : 0 < m
    · simp [hm, H.loopless, G.loopless]
    · simp [hm]

/-- Total number of pebbles in a configuration `C : Fin n → Nat`. -/
def totalPebbles {n : Nat} (C : Fin n → Nat) : Nat :=
  ((List.finRange n).map C).sum

/-- One valid pebbling move: remove 2 pebbles from `u` and place 1 pebble on an adjacent `v`. -/
def FinGraph.PebbleStep {n : Nat} (G : FinGraph n) (C C' : Fin n → Nat) : Prop :=
  ∃ u v : Fin n,
    G.adj u v = true ∧
    2 ≤ C u ∧
    C' u = C u - 2 ∧
    C' v = C v + 1 ∧
    ∀ w : Fin n, w ≠ u → w ≠ v → C' w = C w

/-- Reflexive-transitive closure of valid pebbling moves. -/
inductive FinGraph.PebbleReach {n : Nat} (G : FinGraph n) : (Fin n → Nat) → (Fin n → Nat) → Prop where
  | refl (C : Fin n → Nat) : G.PebbleReach C C
  | step {C₁ C₂ C₃ : Fin n → Nat} : G.PebbleStep C₁ C₂ → G.PebbleReach C₂ C₃ → G.PebbleReach C₁ C₃

/-- Configuration `C` can move at least `t` pebbles onto target root `r`. -/
def FinGraph.RootReachableAt {n : Nat} (G : FinGraph n) (C : Fin n → Nat) (r : Fin n) (t : Nat) : Prop :=
  ∃ C' : Fin n → Nat, G.PebbleReach C C' ∧ t ≤ C' r

/-- Configuration `C` is solvable for target root `r` (can place at least 1 pebble on `r`). -/
def FinGraph.RootSolvable {n : Nat} (G : FinGraph n) (C : Fin n → Nat) (r : Fin n) : Prop :=
  G.RootReachableAt C r 1

/-- The pebbling number `π(G)` is at most `p`: every configuration of at least `p` pebbles
is solvable for every root vertex `r`. -/
def FinGraph.PebblingLe {n : Nat} (G : FinGraph n) (p : Nat) : Prop :=
  ∀ (C : Fin n → Nat) (r : Fin n), p ≤ totalPebbles C → G.RootSolvable C r

end GrahamPebbling
