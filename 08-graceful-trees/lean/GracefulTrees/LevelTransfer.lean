import GracefulTrees.Transfer
import GracefulTrees.AlphaReverse

namespace GracefulTrees.LevelTransfer

/-- Vertices alternate between the low and high ends of the label interval. -/
private def zig (q i : Nat) := if i%2=0 then i/2 else q-i/2

private def label (q : Nat) (v : Fin (q+1)) : Fin (q+1) :=
  ⟨zig q v.val, by have := v.isLt; unfold zig; split <;> omega⟩

private theorem inj {q} (a b : Fin (q+1)) (eq : label q a=label q b) : a=b := by
  have h := congrArg Fin.val eq
  have := a.isLt; have := b.isLt
  change zig q a.val=zig q b.val at h
  unfold zig at h; apply Fin.ext; split at h <;> split at h <;> omega

/-- Edges are indexed by the child, and the root is vertex zero. -/
abbrev parentPattern (q : Nat) (parent : Fin q → Fin (q+1)) : RootedPattern :=
  ⟨q,fun j => (parent j,j.succ),0⟩

private abbrev stage {q} (parent : Fin q → Fin (q+1)) (i : Nat) :=
  parentPattern q (fun j => ⟨min (parent j).val i,
    Nat.lt_of_le_of_lt (Nat.min_le_left ..) (parent j).isLt⟩)

/-- After a transfer the remaining children form a suffix in zigzag order.
Reflection swaps consecutive indices in the suffix, fixing the last index
when the suffix has odd size. -/
private theorem partner {q i s x : Nat} (room : i<q) (parity : s%2=i%2)
    (hx : s≤x) (upper : x≤q) :
    ∃ y, s≤y ∧ y≤q ∧ zig q x+zig q y=zig q i+zig q (i+1) := by
  let y := if x%2=s%2 then min (x+1) q else x-1
  refine ⟨y,?_,?_,?_⟩
  · dsimp [y]; split <;> omega
  · dsimp [y]; split <;> omega
  · dsimp [y,zig]; (repeat' split) <;> omega

/-- If the children of successive parents form consecutive blocks, the transfer
to parent i+1 works when the remaining suffix starts with the parity of i.
There is no parity condition on the final parent's children. -/
theorem ordered_parent_labeling {q} (parent : Fin q → Fin (q+1)) (last : Nat)
    (bound : last≤q) (finalParent : ∀ j, (parent j).val≤last)
    (blocks : ∀ i<last, ∃ s, i+1<s ∧ s%2=i%2 ∧
      ∀ j, i<(parent j).val ↔ s≤j.val+1) :
    Nonempty (RootedLabeling (parentPattern q parent)) := by
  have build (i : Nat) (le : i≤last) : ∃ F : RootedLabeling (stage parent i), F.label=label q := by
    induction i with
    | zero =>
      refine ⟨⟨label q,inj,(by apply Fin.ext; change zig q 0=0; simp [zig]),?_,?_⟩,rfl⟩
      · intro j
        change 0<absDiff (zig q (min (parent j).val 0)) (zig q (j.val+1))
        have hj : j.val<q := j.isLt
        simp [zig,absDiff]; split <;> omega
      · intro j k eq
        change absDiff (zig q (min (parent j).val 0)) (zig q (j.val+1)) =
          absDiff (zig q (min (parent k).val 0)) (zig q (k.val+1)) at eq
        have h (j : Fin q) : absDiff (zig q (min (parent j).val 0)) (zig q (j.val+1)) =
            (label q j.succ).val := by simp [label,zig,absDiff]
        rw [h,h] at eq
        exact Fin.ext (by have hp := congrArg Fin.val (inj _ _ (Fin.ext eq))
                          simp at hp; omega)
    | succ i ih =>
      obtain ⟨F,hF⟩ := ih (by omega)
      obtain ⟨s,hs,par,h⟩ := blocks i (by omega)
      let move (j : Fin q) := decide (i<(parent j).val)
      let a : Fin (q+1) := ⟨i,by omega⟩
      let b : Fin (q+1) := ⟨i+1,by omega⟩
      let G := Transfer.labeling F a b move (by
        intro j hit; have gt : i<(parent j).val := of_decide_eq_true hit
        exact Fin.ext (by change min _ i=i; omega)) (by
        intro j hit; have gt : i<(parent j).val := of_decide_eq_true hit
        obtain ⟨y,sy,yq,eq⟩ := partner (q:=q) (by omega) par ((h j).mp gt)
          (by have hj : j.val<q := j.isLt; omega)
        let k : Fin q := ⟨y-1,by omega⟩
        have ky : k.val+1=y := by dsimp [k]; omega
        refine ⟨k,decide_eq_true ((h k).mpr (by omega)),?_⟩
        rw [hF]
        change zig q (j.val+1)+zig q (k.val+1)=_
        rw [ky]; exact eq)
      have he (j : Fin q) : ((Transfer.reattach (stage parent i) b move).edge j) =
          (stage parent (i+1)).edge j := by
        simp only [Transfer.reattach,stage,parentPattern,move,decide_eq_true_eq]
        split <;> apply Prod.ext <;> first | rfl | apply Fin.ext; dsimp [b]; omega
      refine ⟨⟨G.label,G.inj,G.zero,fun j => ?_,fun j k eq => ?_⟩,hF⟩
      · rw [←he]; exact G.positive j
      · apply G.distinct; rwa [he,he]
  obtain ⟨F,_⟩ := build last (Nat.le_refl _)
  have eq : stage parent last=parentPattern q parent := by
    unfold stage; congr 1; funext j
    apply Fin.ext; exact Nat.min_eq_left (finalParent j)
  exact eq ▸ ⟨F⟩

theorem graceful_ordered_parent_tree {n q} {T : FinTree n}
    (parent : Fin q → Fin (q+1)) (last : Nat) (bound : last≤q)
    (finalParent : ∀ j, (parent j).val≤last)
    (blocks : ∀ i<last, ∃ s, i+1<s ∧ s%2=i%2 ∧ ∀ j, i<(parent j).val ↔ s≤j.val+1)
    (tree : RealizesPattern T (parentPattern q parent)) : IsGraceful T := by
  obtain ⟨F⟩ := ordered_parent_labeling parent last bound finalParent blocks
  exact graceful_of_realizesPattern F tree

/-- The first free child index after processing the parents numbered below i. -/
def firstFree (children : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => firstFree children i + children i

/-- Each internal vertex before the final one has an odd number of children.
The children of each are consecutive and all internal vertices come first.
Both the number of parents and their numbers of children are unbounded. -/
theorem graceful_odd_child_blocks {n q} {T : FinTree n}
    (parent : Fin q → Fin (q+1)) (last : Nat) (children : Nat → Nat)
    (bound : last≤q) (finalParent : ∀ j, (parent j).val≤last)
    (odd : ∀ i<last, children i%2=1)
    (order : ∀ i<last, ∀ j, i<(parent j).val ↔ firstFree children (i+1)≤j.val+1)
    (tree : RealizesPattern T (parentPattern q parent)) : IsGraceful T := by
  have arith (i : Nat) (hi : i≤last) :
      i<firstFree children i ∧ (firstFree children i)%2=(i+1)%2 := by
    induction i with
    | zero => simp [firstFree]
    | succ i ih =>
      have prev := ih (by omega)
      have h := odd i (by omega)
      simp only [firstFree]; omega
  apply graceful_ordered_parent_tree parent last bound finalParent _ tree
  intro i lt
  have step := arith (i+1) (by omega)
  exact ⟨_,step.1,by omega,order i lt⟩

/-- Spiders with an arbitrary odd number of three-edge arms. The ordering
lists the hub and then the three levels, in the same arm order at each level. -/
abbrev threeEdgeArms (m : Nat) :=
  parentPattern (3*m) (fun j => ⟨if j.val<m then 0 else j.val+1-m,by
    have := j.isLt; split <;> omega⟩)

theorem graceful_odd_three_edge_arms {n} {T : FinTree n} (m : Nat) (odd : m%2=1)
    (tree : RealizesPattern T (threeEdgeArms m)) : IsGraceful T := by
  apply graceful_ordered_parent_tree _ (2*m) (by omega) _ _ tree
  · intro j; have := j.isLt; dsimp; split <;> omega
  · intro i hi
    refine ⟨m+i+1,by omega,by omega,?_⟩
    intro j; dsimp; split <;> omega

/-- A branch with root 0 and hub m+s+1. The hub has m other neighbors,
and the last of these can carry s further leaves. For m=0 the construction
also covers a star. -/
abbrev alphaBranch (m s : Nat) : RootedPattern where
  size := m+s+1
  root := 0
  edge j := if j.val≤m then (j.castSucc,Fin.last (m+s+1))
    else (⟨m,by omega⟩,j.castSucc)

private def branchLabel (m s : Nat) : RootedLabeling (alphaBranch m s) := by
  have weight (j : Fin (m+s+1)) :
      edgeWeight (fun v : Fin (m+s+1+1) => v.val) ((alphaBranch m s).edge j) =
        if j.val≤m then m+s+1-j.val else j.val-m := by
    simp only [edgeWeight,absDiff]; split <;> simp <;> omega
  refine ⟨id,fun _ _ eq => eq,rfl,?_,?_⟩
  · intro i; change 0<edgeWeight (fun v : Fin (m+s+1+1) => v.val) ((alphaBranch m s).edge i); rw [weight]; split <;> omega
  · intro i j eq
    change edgeWeight (fun v => v.val) _=edgeWeight (fun v => v.val) _ at eq
    rw [weight,weight] at eq
    have hi : i.val<m+s+1 := i.isLt; have hj : j.val<m+s+1 := j.isLt
    apply Fin.ext; split at eq <;> split at eq <;> omega

private theorem branchCut (m s : Nat) : CrossesCut (branchLabel m s) m := by
  intro j
  change (_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _)
  simp only [branchLabel,id_eq,alphaBranch]
  split <;> simp_all <;> omega

theorem graceful_alpha_branch_join {n} {T : FinTree n} {B : RootedPattern}
    (m s : Nat) (G : RootedLabeling B) (zero : B.root=0)
    (tree : RealizesPattern T ((alphaBranch m s).joinAt B 0)) : IsGraceful T :=
  graceful_zero_alpha_join (branchLabel m s) G ⟨m,by change m<m+s+1+1; omega⟩
    (branchCut m s) zero tree

/-- Attach an arbitrary alpha-admissible single height-three branch to the
root of any odd-block construction. Both parts may have unbounded size. -/
theorem graceful_branch_and_ordered_parents {n q} {T : FinTree n}
    (m s : Nat) (parent : Fin q → Fin (q+1)) (last : Nat) (bound : last≤q)
    (finalParent : ∀ j, (parent j).val≤last)
    (blocks : ∀ i<last, ∃ t, i+1<t ∧ t%2=i%2 ∧ ∀ j, i<(parent j).val ↔ t≤j.val+1)
    (tree : RealizesPattern T ((alphaBranch m s).joinAt (parentPattern q parent) 0)) :
    IsGraceful T := by
  obtain ⟨F⟩ := ordered_parent_labeling parent last bound finalParent blocks
  exact graceful_alpha_branch_join m s F rfl tree

/-- Add one more three-edge arm to a spider with odd arm count. -/
theorem graceful_even_three_edge_arms {n} {T : FinTree n} (m : Nat) (odd : m%2=1)
    (tree : RealizesPattern T ((alphaBranch 1 1).joinAt (threeEdgeArms m) 0)) : IsGraceful T := by
  apply graceful_branch_and_ordered_parents 1 1 _ (2*m) (by omega) _ _ tree
  · intro j; have := j.isLt; dsimp; split <;> omega
  · intro i hi
    refine ⟨m+i+1,by omega,by omega,?_⟩
    intro j; dsimp; split <;> omega

end GracefulTrees.LevelTransfer
