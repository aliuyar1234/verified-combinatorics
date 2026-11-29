import CaccettaHaggkvist.PackedGram6
import CaccettaHaggkvist.ProductTail6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def unzig (z : Nat) : Int := if z%2=0 then (z/2 : Nat) else -((z/2+1 : Nat) : Int)
def scalarGram : Gram where
  rank := 1
  coeff _ _ _ := 1
  dot _ _ _ := 1
  correct := by intros; rfl

def finiteGram (dim rank : Nat) (coef table : Nat → Nat → Int)
    (h : everyNat dim (fun i => everyNat dim (fun j => decide (table i j =
      s (List.range rank) (fun k => coef i k * coef j k)))) = true) : Gram where
  rank := rank
  coeff _ i k := if i < dim then coef i k else 0
  dot _ i j := if i < dim ∧ j < dim then table i j else 0
  correct := by
    intro t i j
    by_cases hi : i < dim <;> by_cases hj : j < dim
    · simpa [hi,hj] using of_decide_eq_true (everyNat_spec (everyNat_spec h i hi) j hj)
    all_goals simp [hi,hj,s_const]

end CaccettaHaggkvist.Canon6
