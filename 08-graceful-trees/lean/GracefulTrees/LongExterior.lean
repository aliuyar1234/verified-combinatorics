import GracefulTrees.SpiderArithmetic
import GracefulTrees.Bridge

namespace GracefulTrees

/-- A long enough pendant arm can be attached anywhere on an alpha-labeled core
while retaining zero at its original root. The arm has b+1 vertices outside the core. -/
theorem alpha_attach_long_arm_labels {A : RootedPattern} (F : RootedLabeling A) (t : Fin (A.size+1))
    (C : CrossesCut F t.val) (u : Fin (A.size+1)) (b : Nat)
    (lowRoom : t.val≤b+(F.label u).val)
    (highRoom : (F.label u).val≤t.val+b+1) :
    ∃ H : RootedLabeling (A.bridge (junctionPath b 0) u 0), ∀ v : Fin (A.size+1),
      (F.label v).val ≤ t.val → (H.label (v.castAdd (b+1))).val = (F.label v).val := by
  let B := junctionPath b 0
  let x := (F.label u).val
  let r := if x≤t.val then b+x-t.val else x-t.val-1
  have bound : r<b+1 := by dsimp [r,x]; split <;> omega
  obtain ⟨g,G,start⟩ := PathArithmetic.ordinaryStart (b+1) r bound
  let label (v : Fin (b+1)) : Fin (b+1) := ⟨g v.val,G.bound _ v.isLt⟩
  have inj (i j : Fin (b+1)) (eq : label i=label j) : i=j :=
    Fin.ext (G.inj _ _ i.isLt j.isLt (congrArg Fin.val eq))
  have surj : ∃ z, label z=0 := by
    let all := List.finRange (b+1)
    have nd : (all.map label).Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (inj _ _ eq)))
    by_cases h : (0 : Fin (b+1))∈all.map label
    · obtain ⟨i,_,e⟩ := List.mem_map.mp h; exact ⟨i,e⟩
    · have lim := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset (l₂:=all) (fun _ _ => List.mem_finRange _)
      simp [all] at lim; omega
  obtain ⟨z,zero⟩ := surj
  let R : RootedLabeling {B with root := z} := by
    refine ⟨label,inj,zero,?_,?_⟩
    · intro i; have hi : i.val<b := i.isLt
      have ne : g i.val≠g (i.val+1) := fun h => by have := G.inj _ _ (by omega) (by omega) h; omega
      change 0<absDiff (g i.val) (g (i.val+1)); unfold absDiff; split <;> omega
    · intro i j e; exact Fin.ext (G.distinct _ _ (by have h : i.val<b := i.isLt; omega)
        (by have h : j.val<b := j.isLt; omega) e)
  have link : absDiff (if x≤t.val then x else x+b+1) (t.val+1+(label 0).val)=b+1 := by
    have first : (label 0).val=r := by change g (0 : Fin (b+1)).val=r; simpa using start
    rw [first]; dsimp [r,x,absDiff]; (repeat' split) <;> omega
  refine ⟨F.bridge R t C u 0 link,?_⟩
  intro v low
  exact (F.bridge_left_val R t C u 0 link v).trans (ite_eq_left low)

theorem alpha_attach_long_arm {A : RootedPattern} (F : RootedLabeling A) (t : Fin (A.size+1))
    (C : CrossesCut F t.val) (u : Fin (A.size+1)) (b : Nat)
    (lowRoom : t.val≤b+(F.label u).val)
    (highRoom : (F.label u).val≤t.val+b+1) :
    Nonempty (RootedLabeling (A.bridge (junctionPath b 0) u 0)) := by
  obtain ⟨H,_⟩ := alpha_attach_long_arm_labels F t C u b lowRoom highRoom
  exact ⟨H⟩

/-- A regular triple-hub family with no restriction on the middle arm or either bridge.
At the left end one exterior arm is strictly longer than the remaining left-to-middle path. -/
theorem graceful_long_exterior_triple {n} {T : FinTree n} (a b m c l d e : Nat)
    (big : a+m+c≤b) (left : a+m≠2 ∨ c≠2) (right : d≠2 ∨ e≠2)
    (pattern : RealizesPattern T ((junctionPath d e).joinAt
      ((((junctionPath (a+m) c).bridge (junctionPath b 0) ⟨a,by change a<a+m+c+1; omega⟩ 0).addPath l).zeroFirst)
      (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F,t,C,_⟩ := alpha_path_prescribed_zero (a+m) c left
  let u : Fin (a+m+c+1) := ⟨a,by omega⟩
  obtain ⟨L⟩ := alpha_attach_long_arm F t C u b
    (by have h : t.val<a+m+c+1 := t.isLt; omega)
    (by have h : (F.label u).val<a+m+c+1 := (F.label u).isLt; omega)
  obtain ⟨G,k,B,_⟩ := alpha_path_prescribed_zero d e right
  exact graceful_zero_alpha_join G (L.addPath l).zeroFirst k B rfl pattern

end GracefulTrees
