import Folkman.OrbitPositive

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular

def offSize (f : Shift → Int) (s : Shift) : Int := if s=0 then 0 else (f s).natAbs

private theorem equal_of_diff (i j : Shift) : difference i j=0 ↔ i=j := by decide +kernel +revert
private theorem translated (i : Shift) : (shifts.map (difference i)).Perm shifts := by decide +kernel +revert

theorem dominant (f : Shift → Int) (μ : Int) (h : μ ≤ f 0-total shifts (offSize f)) (x : Shift → Int) :
    μ*total shifts (fun i => x i*x i) ≤ form shifts (fun i j => f (difference i j)) x := by
  let margin := total shifts (offSize f)
  have low := lower_of_factor shifts ([] : List Unit) (by decide +kernel) (fun i j => f (difference i j))
    (fun _ _ => 0) (fun i j => offSize f (difference i j)) (f 0) margin (by
    intro i _ j _; simp only [gram,total,List.map_nil,List.sum_nil,Int.sub_zero]; by_cases eq : i=j
    · subst j; simp [offSize]
    · have ne : difference i j ≠ 0 := fun h => eq ((equal_of_diff i j).mp h)
      simp only [eq,ne,↓reduceIte,Int.sub_zero,offSize]; omega) (by
    intro i _; rw [sum_add,sum_flip i]
    have s := (total_map shifts (difference i) (offSize f)).symm.trans (total_perm (translated i) (offSize f))
    rw [s]; dsimp [margin]; omega) x
  have nn := sum_nonneg shifts (fun i _ => show 0 ≤ x i*x i by
    by_cases h : 0 ≤ x i; exact Int.mul_nonneg h h; exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h nn) low

/-- The few non-dominant orbit pivots use an integer Gram factor of size 13. -/
theorem small_factor (f : Shift → Int) (μ : Int) (l : Shift → Shift → Int) (e : Int)
    (budget : 13*e ≤ μ)
    (check : ∀ i j : Shift, let err := f (difference i j) - gram shifts l i j - (if i=j then 2*μ else 0);
                            -e ≤ err ∧ err ≤ e) (x : Shift → Int) :
    μ*total shifts (fun i => x i*x i) ≤ form shifts (fun i j => f (difference i j)) x := by
  have low := lower_of_factor shifts shifts (by decide +kernel) (fun i j => f (difference i j)) l
    (fun _ _ => e) (2*μ) μ (fun i _ j _ => check i j) (by
    intro i _; rw [sum_const]; change 13*(e+e) ≤ 2*μ; omega) x
  rwa [show 2*μ-μ=μ by omega] at low

end Folkman.Solution.OrbitMatrix
