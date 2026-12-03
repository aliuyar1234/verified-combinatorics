namespace InducibilityP4

/-- A simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace FinGraph

/-- Sum of a `Nat`-valued function over all elements of `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- True iff `(a, b, c, d)` are pairwise distinct vertices inducing the path `a - b - c - d`
    (with edges `ab`, `bc`, `cd` and non-edges `ac`, `ad`, `bd`). -/
def isPath4 {n : Nat} (G : FinGraph n) (a b c d : Fin n) : Bool :=
  (a.val != b.val) && (a.val != c.val) && (a.val != d.val) &&
    (b.val != c.val) && (b.val != d.val) && (c.val != d.val) &&
    G.adj a b && G.adj b c && G.adj c d &&
    !G.adj a c && !G.adj a d && !G.adj b d

/-- Number of ordered 4-tuples `(a, b, c, d)` inducing the path `a - b - c - d`.
    Because `P₄` has exactly 2 automorphisms (`a-b-c-d` and `d-c-b-a`), every unordered
    4-vertex subset inducing `P₄` is counted exactly twice, so
    `12 * G.p4DirectedCount = 24 * (# induced P₄ subsets)` and
    `ind(P₄, G) = (12 * G.p4DirectedCount) / (n * (n - 1) * (n - 2) * (n - 3))`. -/
def p4DirectedCount {n : Nat} (G : FinGraph n) : Nat :=
  sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d =>
    if G.isPath4 a b c d then 1 else 0))))

/-- Complement graph `Ḡ` (flips every distinct pair). Because `P₄` is self-complementary,
    `G.complement.p4DirectedCount = G.p4DirectedCount`. -/
def complement {n : Nat} (G : FinGraph n) : FinGraph n where
  adj u v := if u = v then false else !G.adj u v
  irrefl v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', G.symm u v]

end FinGraph

end InducibilityP4
