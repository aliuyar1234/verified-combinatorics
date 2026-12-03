import ReedTriangleFree.Critical

namespace ReedTriangleFree.FinGraph

variable {n k : Nat} {G : FinGraph n}

/-- Reachable outside the hole from an a-colored neighbor, along a,b-colored vertices. -/
inductive KempeReach (G : FinGraph n) (hole : Fin n) (c : Fin n → Fin k)
    (a b : Fin k) : Fin n → Prop
  | start {u} : G.adj hole u = true → c u = a → KempeReach G hole c a b u
  | step {u w} : KempeReach G hole c a b u → G.adj u w = true → w ≠ hole →
      (c w = a ∨ c w = b) → KempeReach G hole c a b w

/-- In every coloring off a vertex of an uncolorable graph, each pair of colors
is joined by a Kempe chain between neighbors of the vertex. -/
theorem kempe_lock (bad : ¬ G.Colorable k) (v : Fin n) (c : Fin n → Fin k)
    (hc : ∀ u w, u ≠ v → w ≠ v → G.adj u w = true → c u ≠ c w)
    (a b : Fin k) (ab : a ≠ b) :
    ∃ w, G.adj v w = true ∧ c w = b ∧ KempeReach G v c a b w := by
  classical
  apply Classical.byContradiction
  intro blocked
  let reaches := KempeReach G v c a b
  let t (x : Fin n) := if reaches x then swapColors a b (c x) else c x
  have across {x y} (hx : reaches x) (hy : ¬ reaches y) (ey : y ≠ v)
      (edge : G.adj x y = true) : c y ≠ a ∧ c y ≠ b :=
    ⟨fun h => hy (.step hx edge ey (.inl h)), fun h => hy (.step hx edge ey (.inr h))⟩
  have proper : ∀ x y, x ≠ v → y ≠ v → G.adj x y = true → t x ≠ t y := by
    intro x y nx ny e
    have diff := hc x y nx ny e
    by_cases rx : reaches x <;> by_cases ry : reaches y
    · simp only [t, rx, ry, ↓reduceIte]
      exact fun h => diff (swapColors_injective _ _ h)
    · have ⟨na, nb⟩ := across rx ry ny e
      simp only [t, rx, ry, ↓reduceIte, swapColors]
      split <;> (first | exact Ne.symm nb | split <;> (first | exact Ne.symm na | exact diff))
    · have ⟨na, nb⟩ := across ry rx nx ((G.symm y x).trans e)
      simp only [t, rx, ry, ↓reduceIte, swapColors]
      split <;> (first | exact nb | split <;> (first | exact na | exact diff))
    · simpa [t, rx, ry] using diff
  apply bad
  apply missing_color_extends t proper a
  intro w e
  by_cases rw' : reaches w
  · have nb : c w ≠ b := fun eq => blocked ⟨w, e, eq, rw'⟩
    by_cases eq : c w = a <;> simp [t, rw', swapColors, eq, nb, Ne.symm ab]
  · have na : c w ≠ a := fun eq => rw' (.start e eq)
    simpa [t, rw'] using na

end ReedTriangleFree.FinGraph
