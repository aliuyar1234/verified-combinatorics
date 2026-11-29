import TuranK4Minus.FloorRows

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Variations Weighted

private theorem filtered_clones (base : List (Fin n)) (keep : Fin n → Bool) (v : Fin n → Nat) :
    (clones base v).filter keep = clones (base.filter keep) v := by
  induction base with
  | nil => rfl
  | cons a xs ih =>
    have rep : (List.replicate (v a) a).filter keep = if keep a then List.replicate (v a) a else [] := by
      induction v a with
      | zero => simp
      | succ k hk => cases h : keep a <;> simp_all [List.replicate_succ]
    cases h : keep a <;>
      simpa only [clones,List.flatMap_cons,List.filter_append,List.filter_cons,h,rep,
        Bool.false_eq_true,ite_false,ite_true,List.nil_append] using
        (show (if keep a then List.replicate (v a) a else []) ++ (clones xs v).filter keep =
            (if keep a then List.replicate (v a) a else []) ++ clones (xs.filter keep) v from congrArg (_ ++ ·) ih)

private theorem filter_sum (xs : List α) (keep : α → Bool) (f : α → Int) :
    s xs (fun i => if keep i then f i else 0) = s (xs.filter keep) f := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases h : keep a <;> simp [s,h] at * <;> omega

/-- Three independent vertices land in the indicated proper set. Applying the
induction hypothesis before multiplying by the nonnegative root coefficient
produces no sampling error, at any integer mass. -/
theorem subset_nonnegative (p q : Nat) (H : Hypergraph3 n) (proper : Proper p q H)
    (keep : Fin n → Bool) (omitted : ∃ t, keep t=false) (v : Fin n → Nat) :
    let xs := clones (List.finRange n) v;
    0 ≤ s xs (fun a => if keep a then s xs (fun b => if keep b then s xs (fun c =>
      if keep c then (p : Int)-(q : Int)*Codegree.edge H a b c else 0) else 0) else 0) := by
  let base := (List.finRange n).filter keep
  let xs := clones (List.finRange n) v
  let ys := clones base v
  let ys' := xs.filter keep
  have yy : ys'=ys := filtered_clones _ _ _
  have le := proper keep omitted v
  change q*countOn H ys ≤ p*(mass base v)^3 at le
  have casted : (q : Int)*countOn H ys ≤ (p : Int)*(ys.length : Int)^3 := by
    rw [show ys.length=mass base v from clone_length _ _]
    exact_mod_cast le
  simp only [filter_sum,Int.sub_eq_add_neg,s_add,s_neg,s_mul,s_const,sample_edge_sum]
  change 0 ≤ (ys'.length : Int)*((ys'.length : Int)*((ys'.length : Int)*p)) +
    -((q : Int)*countOn H ys')
  rw [yy]; grind only

/-- After fixing two roots, multiply the induction inequality by the square
of a signed one-vertex flag average. -/
theorem subset_square (p q : Nat) (H : Hypergraph3 n) (proper : Proper p q H)
    (keep : Fin n → Bool) (omitted : ∃ t, keep t=false) (v : Fin n → Nat) (F : Fin n → Int) :
    let xs := clones (List.finRange n) v;
    0 ≤ s xs (fun d => s xs (fun e => F d*F e*s xs (fun a => if keep a then
        s xs (fun b => if keep b then s xs (fun c => if keep c then (p : Int)-(q : Int)*Codegree.edge H a b c
          else 0) else 0) else 0))) := by
  let xs := clones (List.finRange n) v
  let rhs := s xs (fun a => if keep a then s xs (fun b => if keep b then s xs (fun c =>
    if keep c then (p : Int)-(q : Int)*Codegree.edge H a b c else 0) else 0) else 0)
  have h : 0 ≤ rhs := subset_nonnegative p q H proper keep omitted v
  change 0 ≤ s xs (fun d => s xs (fun e => F d*F e*rhs))
  simp only [Int.mul_assoc,s_mul,s_mul_right]
  have square := Int.sq_nonneg (s xs F)
  have ok := Int.mul_nonneg square h
  grind only

end TuranK4Minus.WeightedTransfer
