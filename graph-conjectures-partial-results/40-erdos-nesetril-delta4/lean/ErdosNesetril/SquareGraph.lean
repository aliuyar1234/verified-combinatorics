import ErdosNesetril.Defs
import Std

namespace ErdosNesetril.Solution
open FinGraph

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Each edge i runs from vertex i to its squareNeighbor. The first four run around the square.
def squareNeighbor (v : Fin 108) : Fin 108 :=
  ⟨if v.val < 4 then (v.val+1)%4 else if v.val < 12 then (v.val-4)/2 else 4+(v.val-12)/3,
    by have := v.isLt; split <;> (try split) <;> omega⟩

def squareBranches : FinGraph 108 where
  adj a b := squareNeighbor a == b || squareNeighbor b == a
  loopless := by decide
  symm := by intro a b; simp [Bool.or_comm]

private def sideBit (v : Fin 108) : Nat :=
  if v.val < 4 then v.val%2
  else if v.val < 12 then 1-(v.val-4)/2%2
  else if v.val < 36 then (v.val-12)/6%2 else 1-(v.val-36)/18%2

theorem squareBranches_bipartite : squareBranches.IsBipartite := by
  exact ⟨fun v => sideBit v == 1, by decide⟩

theorem squareBranches_cap : squareBranches.MaxDegAtMost 4 := by
  unfold MaxDegAtMost
  decide

/-- The exterior colors are below 20. The first twelve entries give a completion with 21. -/
def squareBoundaryColor (i : Fin 108) : Fin 21 :=
  let v := i.val
  let special : Array (Fin 21) := #[13,14,18,19,15,16,20,12,15,16,20,17]
  if v < 12 then special[v]!
  else if v < 36 then ⟨6*((v-12)/6%2)+(v-12)%6,by omega⟩
  else
    let t := v-36
    let d := t%9
    if d < 6 then ⟨6*(1-(t/18)%2)+d,by omega⟩
    else ⟨(if t/18 < 2 then 17 else 12)+d-6,by split <;> omega⟩

def squareEdgeConflict (i j : Fin 108) :=
  squareBranches.EdgesConflict i (squareNeighbor i) j (squareNeighbor j)

theorem squareBoundaryColor_valid : ∀ i j, i ≠ j → squareEdgeConflict i j →
    squareBoundaryColor i ≠ squareBoundaryColor j := by
  have tab : ∀ i j, i ≠ j → squareBoundaryColor i = squareBoundaryColor j → ¬squareEdgeConflict i j := by
    unfold squareEdgeConflict EdgesConflict
    decide
  exact fun i j ne hc eq => tab i j ne eq hc

private theorem liftSquareColor (f : Fin 108 → Fin k)
    (proper : ∀ i j, i ≠ j → squareEdgeConflict i j → f i ≠ f j) :
    ∃ c : Fin 108 → Fin 108 → Fin k, (∀ i, c i (squareNeighbor i) = f i) ∧
    (∀ u v, squareBranches.adj u v = true → c u v = c v u) ∧
    (∀ u v x y, squareBranches.adj u v = true → squareBranches.adj x y = true →
      ¬SameUnorderedEdge u v x y → squareBranches.EdgesConflict u v x y → c u v ≠ c x y) := by
  let c := fun (u v : Fin 108) => if squareNeighbor u = v then f u else f v
  have anti : ∀ i, squareNeighbor (squareNeighbor i) ≠ i := by decide
  have fwd (i) : c i (squareNeighbor i) = f i := by simp [c]
  have rev (i) : c (squareNeighbor i) i = f i := by simp [c,anti]
  refine ⟨c,fwd,?_,?_⟩
  · intro u v h
    simp only [squareBranches,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | h
    · rw [fwd,rev]
    · subst u; rw [fwd,rev]
  · intro u v x y ab xy hd hc
    simp only [squareBranches,Bool.or_eq_true,beq_iff_eq] at ab xy
    unfold SameUnorderedEdge at hd
    unfold EdgesConflict at hc
    rcases ab with rfl | ab <;> rcases xy with rfl | xy
    all_goals first | subst_vars | skip
    all_goals simp only [fwd,rev]
    all_goals apply proper
    all_goals (try unfold squareEdgeConflict EdgesConflict) <;> grind [squareBranches.symm]

theorem squareBoundary_extends_21 : ∃ c : Fin 108 → Fin 108 → Fin 21,
    (∀ i, c i (squareNeighbor i) = squareBoundaryColor i) ∧
    (∀ u v, squareBranches.adj u v = true → c u v = c v u) ∧
    (∀ u v x y, squareBranches.adj u v = true → squareBranches.adj x y = true →
      ¬SameUnorderedEdge u v x y → squareBranches.EdgesConflict u v x y → c u v ≠ c x y) :=
  liftSquareColor _ squareBoundaryColor_valid

theorem squareExterior_range : ∀ i : Fin 108, 12 ≤ i.val → (squareBoundaryColor i).val < 20 := by decide

private def freeColor (i : Fin 108) : Fin 8 :=
  let x := i.val
  if h : x < 4 then ⟨x,by omega⟩
  else if x < 12 then ⟨4 + 2*((x-4)/2%2) + (x-4)%2, by omega⟩
  else if x < 36 then
    let v := (x-12)/6
    let j := (x-12)%3
    if j < 2 then ⟨(v+1+j)%4,by omega⟩ else ⟨4+2*(1-v%2),by omega⟩
  else
    let v := (x-36)/18
    let h := (x-36)%3
    if h < 2 then ⟨(v+3*h)%4,by omega⟩ else ⟨4+2*(v%2)+(1-(x-36)/9%2),by omega⟩

theorem squareBranches_upper : squareBranches.HasStrongEdgeColoring 8 := by
  have tab : ∀ i j, i ≠ j → freeColor i = freeColor j → ¬squareEdgeConflict i j := by
    unfold squareEdgeConflict EdgesConflict
    decide
  obtain ⟨c,_,hs,hp⟩ := liftSquareColor freeColor (fun i j ne hc eq => tab i j ne eq hc)
  exact ⟨c,hs,hp⟩

end ErdosNesetril.Solution
