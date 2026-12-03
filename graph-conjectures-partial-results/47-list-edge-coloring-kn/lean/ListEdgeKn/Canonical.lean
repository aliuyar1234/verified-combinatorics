import ListEdgeKn.GraphPolynomial
import ListEdgeKn.Differences

namespace ListEdgeKn.Solution
open Interpolation

/-- Integral finite-difference sum over the common palette 0,...,n-2.
The contribution from an improper coloring vanishes. -/
def signedColoringSum (n : Nat) : Int := coloringSum n (differenceWeights (n-2) 0)

theorem alon_tarsi_signed (n : Nat) (hn : 2 ≤ n) (hs : signedColoringSum n ≠ 0) :
    KnEdgeChoosable n (n-1) := by
  apply alon_tarsi_coloring_sum n hn _ _ _ (canonical_moments _) hs
  have := factorial_nonzero (n-2)
  grind

theorem alon_tarsi_mod (n : Nat) (hn : 2 ≤ n) (modulus : Int)
    (h : lineCoefficient n % modulus ≠ 0) : KnEdgeChoosable n (n-1) := by
  apply alon_tarsi_kn n hn
  intro hz; simp [hz] at h

end ListEdgeKn.Solution
