import TuranK4Minus.SixLayout
import TuranK4Minus.SixPolynomial

namespace TuranK4Minus.SixProof
open FlagBound Orders Canon7 SixEval SixPolynomial CurvatureRecord StrongHost

private theorem filtered (l : List α) (p : α → Bool) (f : α → Int)
    (zero : ∀ a ∈ l, p a=false → f a=0) : s (l.filter p) f = s l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun x hx => zero x (by simp [hx]))
    cases h : p a
    · simp [h,s,zero a (by simp) h] at *; exact tail
    · simp [h,s] at *; exact tail

theorem at_mask (j m : Nat) (low : m &&& 1048575 = JointData.Six.mask j)
    (checked : SixEval.check j = true) :
    s (SixLayout.ending 6) (root6.term (graph m)) = poly j m := by
  simp only [SixEval.check,Bool.and_eq_true,activeOK,beq_iff_eq,coeffOK,List.all_eq_true] at checked
  rw [← GramRecord.sum_perm SixLayout.standard]
  have mapSum : s (JointData.Orders.refs.map Prod.fst) (root6.term (graph m)) =
      s JointData.Orders.refs (fun e => s (List.range 15) (fun k =>
        bitValue m k*lane e (rootMask (JointData.Six.mask j) e) k)) := by
    simp only [s,List.map_map,Function.comp_def]
    apply congrArg List.sum; apply List.map_congr_left; intro e he
    exact low ▸ term_eq m e (List.all_eq_true.mp refs_valid e he)
  rw [mapSum,s_comm]
  unfold poly
  apply congrArg List.sum; apply List.map_congr_left; intro k hk
  rw [s_mul]
  have active : s JointData.Orders.refs (fun e => lane e (rootMask (JointData.Six.mask j) e) k) =
      ScoreTable.signed (JointData.Six.coeff (15*j+k)) := by
    have witness := checked.2 k hk
    rw [checked.1,filtered] at witness
    · exact witness
    · intro e _ off
      have z : JointData.Roots.curve6 (rootMask (JointData.Six.mask j) e)=0 := by simpa using off
      simp only [lane,curvAt,z,Nat.zero_shiftRight,Nat.zero_and,Nat.mul_zero,Int.natCast_zero,
        Int.neg_zero,Int.zero_mul,Int.add_zero]
  rw [active]; unfold bitValue; split <;> simp

theorem host (i : Fin 8157) (ok : StrongHost.check i = true)
    (checks : ∀ j, j<106 → SixEval.check j=true) :
    s Layout7.layouts (root6.term (graph (Orbit.host i))) = s (List.range 7) (StrongHost.six i) := by
  apply SixLayout.host _ i ok
  intro g hg
  have flags := ok
  simp only [StrongHost.check,Bool.and_eq_true,List.all_eq_true] at flags
  have hit := flags.1 g (List.mem_range.mpr hg)
  simp only [oriented,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  exact at_mask _ _ hit.2 (checks _ hit.1.1.2)

end TuranK4Minus.SixProof
