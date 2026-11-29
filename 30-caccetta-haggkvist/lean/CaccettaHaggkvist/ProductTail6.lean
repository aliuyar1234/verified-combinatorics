import CaccettaHaggkvist.ProductScore6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate

def ProductBlock.attach (b : ProductBlock r) (last : ParentSet r) :=
  { b with parents := b.parents ++ [last] }

private theorem paired_last (f : β → α → Int) (br : List β) (xs : List α)
    (b : β) (x : α) (hlen : br.length=xs.length) :
    pairedProduct f (br++[b]) (xs++[x]) = pairedProduct f br xs * f b x := by
  induction br generalizing xs with
  | nil => cases xs <;> simp_all [pairedProduct]
  | cons a br ih =>
    cases xs with
    | nil => simp at hlen
    | cons u xs => simp only [List.cons_append, pairedProduct, ih xs (by simpa using hlen), Int.mul_assoc]

theorem ProductBlock.attach_eval (b : ProductBlock r) (last : ParentSet r) (p q : Nat)
    (R : α → α → E) (stem : List α) (x : α)
    (h : r + (b.extension+(b.extension+b.parents.length)) = stem.length) :
    (b.attach last).eval p q R (stem++[x]) =
    b.eval p q R stem * rootTerm R (stem.take r) p q last x := by
  let roots := stem.take r
  let tail := stem.drop r
  let left := tail.take b.extension
  let rest := tail.drop b.extension
  let right := rest.take b.extension
  let tests := rest.drop b.extension
  have he : stem = roots++(left++(right++tests)) := by simp only [roots,tail,left,rest,right,tests,List.take_append_drop]
  have hr : roots.length=r := by simp [roots]; omega
  have hl : left.length=b.extension := by simp [left,tail]; omega
  have hy : right.length=b.extension := by simp [right,rest,tail]; omega
  have ht : b.parents.length=tests.length := by simp [tests,rest,tail]; omega
  conv => lhs; rw [he]
  conv => rhs; rw [he]
  simp only [List.append_assoc, ProductBlock.eval, ProductBlock.attach, List.take_left' hr,
    List.drop_left' hr, List.take_left' hl, List.drop_left' hl, List.take_left' hy, List.drop_left' hy]
  unfold ProductBlock.parts
  split <;> simp [paired_last _ _ _ _ _ ht,Int.mul_assoc]

structure TailGroup (r : Nat) where
  last : ParentSet r
  pieces : List (ProductBlock r)

def tailBlocks (groups : List (TailGroup r)) : List (ProductBlock r) :=
  groups.flatMap fun grp => grp.pieces.map (fun b => b.attach grp.last)

def prefixSum (g : TailGroup r) (p q : Nat) (R : α → α → E) (stem : List α) : Int :=
  s g.pieces fun b =>
    if r+(b.extension+(b.extension+b.parents.length))=5 then b.eval p q R stem else 0

private theorem sum_flat {xs : List α} (rows : α → List β) (val : β → Int) :
    s (xs.flatMap rows) val = s xs (fun x => s (rows x) val) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [s,List.flatMap_cons,List.map_append,List.sum_append] using congrArg (s (rows a) val + ·) ih

theorem tail_factor (groups : Matrix → List (TailGroup r)) (p q : Nat) (R : α → α → E)
    (stem : List α) (z : α) (hr : r≤5) (hlen : stem.length=5) :
    groupEval (fun m => tailBlocks (groups m)) p q R (stem++[z]) =
    s (groups (rootsDiagram R (stem.take r))) (fun g =>
      prefixSum g p q R stem * rootTerm R (stem.take r) p q g.last z) := by
  unfold groupEval tailBlocks
  rw [List.take_append_of_le_length (by omega),sum_flat]
  congr 1; funext g
  unfold prefixSum
  rw [← s_mul_right]
  simp only [s,List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro b _
  by_cases h : r+(b.extension+(b.extension+b.parents.length)) = 5
  · have he : r+((b.attach g.last).extension+((b.attach g.last).extension+
        (b.attach g.last).parents.length))=6 ∧ (b.attach g.last).parents≠[] := by
      simp [ProductBlock.attach]; omega
    simp only [if_pos he,if_pos h]
    exact b.attach_eval g.last p q R stem z (by omega)
  · have he : ¬ (r+((b.attach g.last).extension+((b.attach g.last).extension+
        (b.attach g.last).parents.length))=6 ∧ (b.attach g.last).parents≠[]) := by
      simp [ProductBlock.attach]; omega
    simp [he,h]

end CaccettaHaggkvist.Canon6
