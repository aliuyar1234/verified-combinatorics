import GracefulTrees.Defs

namespace GracefulTrees

/-- Replacing one edge of weight `d` by three edges carrying `d,q+1,q+2`
forces the parity of the difference of the endpoint labels to change. -/
theorem two_vertex_subdivision_flips_parity (a x y b d q : Nat)
    (h : [absDiff a x, absDiff x y, absDiff y b].Perm [d, q+1, q+2]) :
    absDiff a b % 2 ≠ d % 2 := by
  have sum := h.sum_nat
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at sum
  unfold absDiff at sum ⊢
  (repeat' split at sum) <;> split <;> omega

/-- A two-vertex subdivision cannot keep the endpoint difference and replace
just the subdivided edge's weight with that weight and the two new maxima. -/
theorem no_fixed_weight_two_vertex_subdivision (a x y b q : Nat) :
    ¬ [absDiff a x, absDiff x y, absDiff y b].Perm [absDiff a b, q+1, q+2] := by
  intro h
  exact two_vertex_subdivision_flips_parity a x y b _ q h rfl

end GracefulTrees
