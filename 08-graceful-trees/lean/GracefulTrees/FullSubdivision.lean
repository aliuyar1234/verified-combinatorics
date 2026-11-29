import GracefulTrees.LevelTransfer

namespace GracefulTrees.FullSubdivision

open LevelTransfer

private def old {q} (v : Fin (q+1)) : Fin (q+q+1) := ⟨v.val,by have := v.isLt; omega⟩
private def middle {q} (j : Fin q) : Fin (q+q+1) := ⟨q+1+j.val,by have := j.isLt; omega⟩

/-- The first edge of each pair joins the parent to the midpoint. The second
joins that midpoint to the child. -/
abbrev pattern {q} (p : Fin q → Fin (q+1)) : RootedPattern where
  size := q+q
  root := old 0
  edge := Fin.addCases (fun j => (old (p j),middle j)) (fun j => (middle j,old j.succ))

private def idx (q : Nat) (x : Fin (q+q+1)) : Fin (q+1) :=
  ⟨if x.val≤q then x.val else x.val-q,by have := x.isLt; split <;> omega⟩

private def side {q} (color : Fin (q+1) → Bool) (x : Fin (q+q+1)) :=
  if x.val≤q then color (idx q x) else !(color (idx q x))

private theorem coords {q} (color : Fin (q+1) → Bool) (v : Fin (q+1)) (j : Fin q) :
    idx q (old v)=v ∧ idx q (middle j)=j.succ ∧ side color (old v)=color v ∧
      side color (middle j)= !(color j.succ) := by
  have lo : (old v).val≤q := by change v.val≤q; have := v.isLt; omega
  have hi : ¬(middle j).val≤q := by change ¬q+1+j.val≤q; omega
  have a : idx q (old v)=v := Fin.ext (by simp [idx,old,Nat.le_of_lt_succ v.isLt])
  have b : idx q (middle j)=j.succ := Fin.ext (by simp only [idx,middle,Fin.val_succ,show ¬q+1+j.val≤q by omega,ite_false]; omega)
  exact ⟨a,b,by simp [side,lo,a],by simp [side,hi,b]⟩

private def value (q v : Nat) (b : Bool) := if b then 2*(q-v)+1 else 2*v

/-- Double the weights of the old edges. The added edges give the odd weights,
one per nonroot vertex. Alternating the two labels in each vertex pair ensures
that the parent edges join vertices on matching sides. -/
def labeling {q} {p : Fin q → Fin (q+1)} (F : RootedLabeling (parentPattern q p))
    (color : Fin (q+1) → Bool) (root : color 0=false)
    (cross : ∀ j, color (p j)= !(color j.succ)) : RootedLabeling (pattern p) := by
  let h (v : Fin (q+1)) := (F.label v).val
  have small (v) : h v≤q := Nat.le_of_lt_succ (F.label v).isLt
  have hinj (v w) (e : h v=h w) : v=w := F.inj _ _ (Fin.ext e)
  have zero : h 0=0 := congrArg Fin.val F.zero
  have notroot (x : Fin (q+q+1)) (s : side color x=true) : idx q x≠0 := by
    intro e; by_cases a : x.val≤q
    · simp [side,a,e,root] at s
    · have eq := congrArg Fin.val e
      simp [idx,a] at eq; omega
  let f (x : Fin (q+q+1)) : Fin (q+q+1) :=
    ⟨value q (h (idx q x)) (side color x),by
      have := small (idx q x)
      cases eq : side color x with
      | false => simp [value]; omega
      | true =>
        have ne : h (idx q x)≠0 := fun e => notroot x eq (hinj _ _ (e.trans zero.symm))
        simp [value]; omega⟩
  let w (i : Fin (q+q)) := edgeWeight (fun x => (f x).val) ((pattern p).edge i)
  let base (j : Fin q) := absDiff (h (p j)) (h j.succ)
  let odd (j : Fin q) := absDiff (2*(h j.succ)) (2*(q-h j.succ)+1)
  have first (j : Fin q) : w (j.castAdd q)=2*base j := by
    obtain ⟨a,b,c,d⟩ := coords color (p j) j
    simp only [w,Fin.addCases_left,edgeWeight,f,a,b,c,d,cross j,base,value,absDiff]
    have := small (p j); have := small j.succ
    cases color j.succ <;> simp <;> (repeat' split) <;> omega
  have last (j : Fin q) : w (Fin.natAdd q j)=odd j := by
    obtain ⟨a,b,c,d⟩ := coords color j.succ j
    simp only [w,Fin.addCases_right,edgeWeight,f,a,b,c,d,odd,value,absDiff]
    cases color j.succ <;> simp <;> (repeat' split) <;> omega
  have positive (j : Fin q) : 0<base j := F.positive j
  have apart (i j : Fin q) : 2*base i≠odd j := by
    dsimp [odd,absDiff]; split <;> omega
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x y eq
    have e := congrArg Fin.val eq
    change value q (h (idx q x)) (side color x)=value q (h (idx q y)) (side color y) at e
    have := small (idx q x); have := small (idx q y)
    have both : side color x=side color y ∧ h (idx q x)=h (idx q y) := by
      cases sx : side color x <;> cases sy : side color y <;> simp [value,sx,sy] at e ⊢ <;> omega
    have idEq := hinj _ _ both.2
    have bit := both.1
    have valEq := congrArg Fin.val idEq
    by_cases a : x.val≤q <;> by_cases b : y.val≤q <;>
      simp [side,a,b,idEq] at bit <;> simp [idx,a,b] at valEq <;> exact Fin.ext (by omega)
  · apply Fin.ext; change value q (h (idx q (old 0))) (side color (old 0))=0
    simp [side,root,zero,value,old,idx,h]
  · intro i; change 0<w i
    induction i using Fin.addCases with
    | left j => rw [first]; have := positive j; omega
    | right j => rw [last]; dsimp [odd,absDiff]; split <;> omega
  · intro i j; change w i=w j → _
    induction i using Fin.addCases <;> induction j using Fin.addCases
    case left.left i j =>
      rw [first,first]; intro eq
      exact congrArg (Fin.castAdd q) (F.distinct i j (by change base i=base j; omega))
    case left.right i j => rw [first,last]; exact fun e => False.elim (apart i j e)
    case right.left i j => rw [last,first]; exact fun e => False.elim (apart j i e.symm)
    case right.right i j =>
      rw [last,last]; intro eq
      have := small i.succ; have := small j.succ
      have eqv : h i.succ=h j.succ := by unfold odd absDiff at eq; split at eq <;> split at eq <;> omega
      have same := congrArg Fin.val (hinj _ _ eqv)
      exact congrArg (Fin.natAdd q) (Fin.ext (by simp at same; exact same))

/-- Subdivide every edge of the double star whose hubs have l and r pendant
leaves. Both leaf counts are unrestricted. -/
abbrev doubleStarParent (l r : Nat) (j : Fin (1+l+r)) : Fin (1+l+r+1) :=
  if j.val=0 ∨ l<j.val then 0 else ⟨1,by omega⟩

theorem graceful_subdivided_double_stars {n} {T : FinTree n} (l r : Nat)
    (tree : RealizesPattern T (pattern (doubleStarParent l r))) : IsGraceful T := by
  let q := 1+l+r
  let h (v : Fin (q+1)) : Fin (q+1) := ⟨if v.val=0 then 0 else if v.val=1 then l+1
    else if v.val≤l+1 then l+2-v.val else q-(v.val-(l+2)),by
      have := v.isLt; dsimp [q] at *; (repeat' split) <;> omega⟩
  have wt (j : Fin q) : edgeWeight (fun v => (h v).val) ((parentPattern q (doubleStarParent l r)).edge j) =
      if j.val=0 then l+1 else if j.val≤l then j.val else q+l+1-j.val := by
    have hj := j.isLt
    simp only [doubleStarParent,edgeWeight,h,absDiff,Fin.val_succ]
    dsimp [q] at *; split <;> simp only [Fin.val_zero] <;> (repeat' split) <;> simp_all <;> omega
  let F : RootedLabeling (parentPattern q (doubleStarParent l r)) :=
    ⟨h,by
      intro u v eq; have hu : u.val<q+1 := u.isLt; have hv : v.val<q+1 := v.isLt
      have e := congrArg Fin.val eq; dsimp [h,q] at *; apply Fin.ext
      (repeat' split at e) <;> omega,by apply Fin.ext; simp [h],by
      intro j; rw [wt]; have hj : j.val<q := j.isLt; (repeat' split) <;> omega,by
      intro i j eq; rw [wt,wt] at eq
      have hi : i.val<q := i.isLt; have hj : j.val<q := j.isLt; dsimp [q] at *
      apply Fin.ext; (repeat' split at eq) <;> omega⟩
  let c (v : Fin (q+1)) := decide (v.val=1 ∨ l+1<v.val)
  apply graceful_of_realizesPattern (labeling F c (by simp [c]) ?_) tree
  intro j; dsimp [doubleStarParent,c]; split <;> simp_all <;> omega

end GracefulTrees.FullSubdivision
