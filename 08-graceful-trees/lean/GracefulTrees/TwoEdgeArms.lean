import GracefulTrees.TipOne

namespace GracefulTrees

/-- Three two-edge arms, hub first and then the arms in outward order. -/
abbrev threeTwoArms : RootedPattern where
  size := 6
  root := 0
  edge := fun e => (if e.val = 2 ∨ e.val = 4 then 0 else e.castSucc, e.succ)

private def checkedOne (P : RootedPattern) (z : Fin (P.size+1)) (f : Fin (P.size+1) → Fin (P.size+1))
    (inj : ∀ a b, f a = f b → a = b) (hz : f z = 0)
    (pos : ∀ i, 0 < edgeWeight (fun v => (f v).val) (P.edge i))
    (dist : ∀ i j, edgeWeight (fun v => (f v).val) (P.edge i) =
      edgeWeight (fun v => (f v).val) (P.edge j) → i = j)
    (one : (f P.root).val = 1) : TipOne P :=
  ⟨z, ⟨f, inj, hz, pos, dist⟩, one⟩

/-- Every bridge prefix ending k edges from the hub has a labeling with one
at its tip, including k=0 where the attachment is the hub itself. -/
def three_two_arms_tip_one : (k : Nat) → TipOne (threeTwoArms.addPath k)
  | 0 => checkedOne _ 2 (fun i => (#[1,6,0,5,2,3,4] : Array (Fin 7))[i.val]!)
      (by dsimp [RootedPattern.addPath, RootedPattern.addLeaf, threeTwoArms] <;> decide)
      (by rfl) (by decide) (by decide) (by decide)
  | 1 => checkedOne _ 0 (fun i => (#[0,7,3,6,4,5,2,1] : Array (Fin 8))[i.val]!)
      (by dsimp [RootedPattern.addPath, RootedPattern.addLeaf, threeTwoArms] <;> decide)
      (by rfl) (by decide) (by decide) (by decide)
  | 2 => checkedOne _ 0 (fun i => (#[0,8,2,7,6,5,3,4,1] : Array (Fin 9))[i.val]!)
      (by dsimp [RootedPattern.addPath, RootedPattern.addLeaf, threeTwoArms] <;> decide)
      (by rfl) (by decide) (by decide) (by decide)
  | k+3 => (three_two_arms_tip_one k).extendThree

/-- The two two-edge exterior arms, numbered as a five-vertex path. -/
abbrev twoTwoArms : RootedPattern where
  size := 4
  root := 1
  edge := fun i => (i.castSucc, i.succ)

private def outerLabel : RootedLabeling twoTwoArms where
  label i := (#[4,0,3,1,2] : Array (Fin 5))[i.val]!
  inj := by decide
  zero := by decide
  positive := by decide
  distinct := by decide

/-- Join the degree-three hub to the degree-four hub by a bridge of length
k+1. All five exterior arms have length two. -/
abbrev two_edge_double_hub (k : Nat) : RootedPattern :=
  let B := threeTwoArms.addPath k
  twoTwoArms.bridge B 2 B.root

theorem graceful_two_edge_double_hub {n : Nat} {T : FinTree n} (k : Nat)
    (hT : RealizesPattern T (two_edge_double_hub k)) : IsGraceful T := by
  let B := threeTwoArms.addPath k
  let H := three_two_arms_tip_one k
  have cross : CrossesCut outerLabel 1 := by
    unfold CrossesCut
    decide
  have link : absDiff (3 + B.size + 1) (1+1+(H.graceful.label B.root).val) = B.size+1 := by
    rw [H.one]; unfold absDiff; split <;> omega
  let F := outerLabel.bridge H.graceful 1 cross 2 B.root (by
    change absDiff (if 3 ≤ 1 then 3 else 3+B.size+1) (1+1+(H.graceful.label B.root).val) = B.size+1
    simpa only [show ¬3 ≤ 1 by decide, ite_false] using link)
  exact graceful_of_realizesPattern F hT

end GracefulTrees
