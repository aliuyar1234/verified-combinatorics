namespace TuranK4Minus

/-!
# Frozen Definitions for the Turán Density of K₄⁽³⁾⁻ (Three Edges on Four Vertices)

DO NOT MODIFY THIS FILE.
-/

/-- A finite 3-uniform hypergraph on `Fin n`, represented by a symmetric irreflexive
adjacency predicate on ordered triples. Every unordered edge `{a, b, c}` contributes
exact 6 ordered triples. -/
structure Hypergraph3 (n : Nat) where
  edge : Fin n → Fin n → Fin n → Bool
  irrefl : ∀ a b c : Fin n, (a = b ∨ b = c ∨ a = c) → edge a b c = false
  symm12 : ∀ a b c : Fin n, edge a b c = edge b a c
  symm23 : ∀ a b c : Fin n, edge a b c = edge a c b

/-- Number of ordered triples `(a, b, c)` forming an edge of `H` (`= 6 * |E(H)|`). -/
def Hypergraph3.orderedEdgeCount {n : Nat} (H : Hypergraph3 n) : Nat :=
  ((List.finRange n).flatMap fun a =>
    (List.finRange n).flatMap fun b =>
      (List.finRange n).filter fun c => H.edge a b c).length

/-- `H` is `K₄⁽³⁾⁻`-free: no 4 vertices span 3 or more edges.
(By irreflexivity and S₃-symmetry, any 3 triples on 4 vertices share an apex `a`,
so forbidding `edge a b c ∧ edge a b d ∧ edge a c d` forbids every copy of `K₄⁽³⁾⁻`.) -/
def Hypergraph3.K4MinusFree {n : Nat} (H : Hypergraph3 n) : Prop :=
  ∀ a b c d : Fin n,
    ¬(H.edge a b c = true ∧ H.edge a b d = true ∧ H.edge a c d = true)

end TuranK4Minus
