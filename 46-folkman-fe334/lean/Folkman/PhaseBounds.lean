import Folkman.Phase

namespace Folkman.Solution.Phase
open Gram

def indices : List (Fin 13) := List.finRange 13

/-- The finite table gives a lower bound on the full integer frame form for
arbitrary integer data. -/
theorem frame_lower (x : Fin 13 → Int) :
    (13 * scale^2 - 338 * scale) * total indices (fun i => x i*x i) ≤
    form indices (fun i j => correlation i.val j.val) x := by
  apply lower_of_factor indices ([] : List Unit) (by decide +kernel) _
    (fun _ _ => 0) (fun _ _ => 26*scale)
  · intro i _ j _
    have h := frame_table i j
    simpa [gram,total,within] using h
  · intro _ _
    decide +kernel

private def err (d i j : Fin 13) :=
  shiftEntry i.val j.val d.val - (if (i.val+d.val)%13 = j.val then 13*scale^3 else 0)

private theorem pointwise (d i j : Fin 13) (a b : Int) :
    -(52*scale^2) * (a*a + b*b) ≤ 2 * (a * err d i j * b) := by
  have ⟨lo,hi⟩ := shift_table i j d
  change -(52*scale^2) ≤ err d i j at lo
  change err d i j ≤ 52*scale^2 at hi
  have sq (v : Int) : 0 ≤ v*v := by
    by_cases h : 0 ≤ v
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₁ := Int.mul_nonneg (show 0 ≤ 52*scale^2 + err d i j by omega) (sq (a+b))
  have h₂ := Int.mul_nonneg (show 0 ≤ 52*scale^2 - err d i j by omega) (sq (a-b))
  grind

private theorem const_sum (c : Int) : total indices (fun _ => c) = 13*c := by
  conv => lhs; arg 2; ext i; rw [← Int.mul_one c]
  rw [sum_mul]
  change c*13 = 13*c
  exact Int.mul_comm _ _

/-- Error when a synthesized shift is tested on data from two different edge
orbits. This applies before summing the graph's signed incidence coefficients. -/
theorem shift_bilinear_error (d : Fin 13) (x y : Fin 13 → Int) :
    -(676*scale^2) * (total indices (fun i => x i*x i) + total indices (fun j => y j*y j)) ≤
    2 * total indices (fun i => total indices (fun j =>
      x i * (shiftEntry i.val j.val d.val -
        (if (i.val+d.val)%13 = j.val then 13*scale^3 else 0)) * y j)) := by
  have h := sum_mono indices (fun i _ => sum_mono indices (fun j _ => pointwise d i j (x i) (y j)))
  simp only [sum_mul,sum_add,const_sum] at h
  rw [show (fun i => x i * (13 * x i)) = (fun i => 13 * (x i * x i)) by funext i; grind, sum_mul] at h
  change _ ≤ 2 * total indices (fun i => total indices (fun j => x i * err d i j * y j))
  grind

end Folkman.Solution.Phase
