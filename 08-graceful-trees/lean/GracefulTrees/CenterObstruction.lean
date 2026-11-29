import GracefulTrees.Pendant

namespace GracefulTrees

/-- A central edge with one cherry (a parent with two leaves) at either end.
The two centers are vertices 0 and 4. -/
abbrev doubleCherry : RootedPattern where
  size := 7
  root := 0
  edge i := (if i.val=0 ∨ i.val=3 then 0 else if i.val<3 then 1 else if i.val=4 then 4 else 5,i.succ)

private def collision (u a b v c d : Fin 6) : Prop :=
  [u,a,b,v,c,d].Nodup →
    ¬ [u.val+1,absDiff u.val a.val,absDiff u.val b.val,7,6-v.val,
       absDiff v.val c.val,absDiff v.val d.val].Nodup

private instance (u a b v c d : Fin 6) : Decidable (collision u a b v c d) :=
  inferInstanceAs (Decidable (_ → ¬ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhausted : ∀ u a b v c d, collision u a b v c d := by decide +kernel

/-- Prescribing the minimum and maximum at the two centers already fails
on this eight-vertex diameter-five tree. -/
theorem double_cherry_center_obstruction (F : RootedLabeling doubleCherry) :
    (F.label 4).val≠7 := by
  intro top
  have z : F.label 0=0 := F.zero
  let ix (j : Fin 6) : Fin 8 := ⟨if j.val<3 then j.val+1 else j.val+2,by
    have := j.isLt; split <;> omega⟩
  have notEnds (j : Fin 6) : ix j≠0 ∧ ix j≠4 := by
    have h := j.isLt
    constructor <;> intro eq <;> have e := congrArg Fin.val eq <;> dsimp [ix] at e <;>
      split at e <;> omega
  have bounds (j) : 1≤(F.label (ix j)).val ∧ (F.label (ix j)).val≤6 := by
    have a := (notEnds j).1; have b := (notEnds j).2
    have r : (F.label (ix j)).val<8 := (F.label _).isLt
    have nz : (F.label (ix j)).val≠0 := fun eq => a (F.inj _ _ ((Fin.ext eq).trans z.symm))
    have nt : (F.label (ix j)).val≠7 := fun eq => b (F.inj _ _ (Fin.ext (eq.trans top.symm)))
    omega
  let t (j : Fin 6) : Fin 6 := ⟨(F.label (ix j)).val-1,by have := bounds j; omega⟩
  have tv (j) : (F.label (ix j)).val=(t j).val+1 := by dsimp [t]; have := bounds j; omega
  have nd : ((List.finRange 6).map t).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp (by
      intro i j ne eq
      have e := congrArg Fin.val eq
      have v := F.inj _ _ (Fin.ext (show (F.label (ix i)).val=(F.label (ix j)).val by
        rw [tv i,tv j,e]))
      have hit := congrArg Fin.val v
      dsimp [ix] at hit; apply ne; apply Fin.ext; split at hit <;> split at hit <;> omega))
  have bad := exhausted (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) nd
  let w (i : Fin 7) := edgeWeight (fun x => (F.label x).val) (doubleCherry.edge i)
  have ws : ((List.finRange 7).map w).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (F.distinct _ _ eq))
  change [absDiff (F.label 0).val (F.label 1).val,absDiff (F.label 1).val (F.label 2).val,
    absDiff (F.label 1).val (F.label 3).val,absDiff (F.label 0).val (F.label 4).val,
    absDiff (F.label 4).val (F.label 5).val,absDiff (F.label 5).val (F.label 6).val,
    absDiff (F.label 5).val (F.label 7).val].Nodup at ws
  have same (a b : Nat) : absDiff (a+1) (b+1)=absDiff a b := by unfold absDiff; simp
  have cap : absDiff 6 (t 3).val=6-(t 3).val := by have := (t 3).isLt; unfold absDiff; split <;> omega
  have one : ix 0=1 := rfl
  have two : ix 1=2 := rfl
  have three : ix 2=3 := rfl
  have five : ix 3=5 := rfl
  have six : ix 4=6 := rfl
  have seven : ix 5=7 := rfl
  rw [z,top,←one,←two,←three,←five,←six,←seven,tv,tv,tv,tv,tv,tv] at ws
  apply bad
  simpa only [Fin.val_zero,same,cap,show ∀ x, absDiff 0 x=x by intro x; simp [absDiff]] using ws

end GracefulTrees
