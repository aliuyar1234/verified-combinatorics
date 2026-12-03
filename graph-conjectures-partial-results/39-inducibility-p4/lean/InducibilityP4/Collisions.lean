import InducibilityP4.Blowup

namespace InducibilityP4.Collisions

private def pair : FinGraph 2 where
  adj i j := i != j
  irrefl := by decide
  symm := by decide

private def side (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

private def deletePair {n} (G : FinGraph n) (a b : Fin n) : FinGraph n where
  adj u v := G.adj u v && !((u == a && v == b) || (v == a && u == b))
  irrefl v := by simp [G.irrefl]
  symm u v := by rw [G.symm u v, Bool.or_comm (u == a && v == b)]

/-- Sampling a single edge with two copies on each side gives a four-cycle.
Deleting one edge of the sample creates a path. Deleting the base edge first creates none. -/
theorem edge_collision :
    (deletePair (pair.pullback side) 0 2).p4DirectedCount = 2 ∧
    ((deletePair pair 0 1).pullback side).p4DirectedCount = 0 := by decide

private def oneEdge : FinGraph 3 where
  adj u v := (u == 0 && v == 1) || (v == 0 && u == 1)
  irrefl := by decide
  symm := by decide

private def labels (i : Fin 4) : Fin 3 :=
  if i.val < 2 then 0 else if i.val == 2 then 1 else 2

private def switchStar {n} (G : FinGraph n) (root : Fin n) : FinGraph n where
  adj u v := if (u == root) != (v == root) then !G.adj u v else G.adj u v
  irrefl v := by simp [G.irrefl]
  symm u v := by
    rw [G.symm u v]
    cases u == root <;> cases v == root <;> rfl

/-- Switching the star of a sampled copy of a root can create a path even when
the base has only three vertices and every graph on the base has zero paths. -/
theorem star_collision :
    (switchStar (oneEdge.pullback labels) 0).p4DirectedCount = 2 ∧
    ((switchStar oneEdge 0).pullback labels).p4DirectedCount = 0 := by decide

end InducibilityP4.Collisions
