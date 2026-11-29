import GracefulTrees.TripleLayout

namespace GracefulTrees.TripleLayout

/-- Split the affine tests of one numbering map before expanding the next. -/
macro "layout_cases" : tactic =>
  `(tactic| repeat' (split <;> try (exfalso; omega)))

def ends (Q : RootedPattern) (i : Fin Q.size) : Nat × Nat :=
  ((Q.edge i).1.val,(Q.edge i).2.val)

theorem pathSize (Q : RootedPattern) (k : Nat) : (Q.addPath k).size=Q.size+k := by
  induction k with
  | zero => rfl
  | succ k ih => change (Q.addPath k).size+1=Q.size+(k+1); omega

theorem pathRoot (Q : RootedPattern) (k : Nat) :
    (Q.addPath k).root.val=if k=0 then Q.root.val else Q.size+k := by
  cases k with
  | zero => simp [RootedPattern.addPath]
  | succ k => change (Q.addPath k).size+1=_; simp [pathSize]; omega

theorem pathEnds (Q : RootedPattern) (k : Nat) (i : Fin (Q.addPath k).size) :
    ends (Q.addPath k) i = if h : i.val<Q.size then ends Q ⟨i.val,h⟩
      else (if i.val=Q.size then Q.root.val else i.val,i.val+1) := by
  induction k with
  | zero => have h : i.val<Q.size := i.isLt; simp [h,RootedPattern.addPath]; rfl
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      have h : ¬(Q.addPath k).size<Q.size := by rw [pathSize]; omega
      simp only [ends,RootedPattern.addPath,RootedPattern.addLeaf,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last]
      rw [dite_eq_right h,pathRoot,pathSize]; split <;> split <;> simp_all
    | cast i =>
      simpa only [ends,RootedPattern.addPath,RootedPattern.addLeaf,Fin.lastCases_castSucc,Fin.val_castSucc] using ih i

end GracefulTrees.TripleLayout
