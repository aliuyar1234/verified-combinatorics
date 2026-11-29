import Folkman.Gram

namespace Folkman.Solution.Phase

/-- Integer coordinates of the thirteen phase samples. All accuracy statements
below are finite integer identities or inequalities. -/
def scale : Int := 536870912
def re (r : Nat) : Int := (#[536870912, 475375584, 304977439, 64712637, -190377049, -401853648, -521270419, -521270419, -401853648, -190377049, 64712637, 304977439, 475375584] : Array Int)[r % 13]!
def im (r : Nat) : Int := (#[0, 249496353, 441836099, 532956519, 501983023, 356011266, 128481619, -128481619, -356011266, -501983023, -532956519, -441836099, -249496353] : Array Int)[r % 13]!

def within (r tolerance : Int) : Prop := -tolerance ≤ r ∧ r ≤ tolerance
instance (r t : Int) : Decidable (within r t) := inferInstanceAs (Decidable (_ ∧ _))

/-- Uniform error of multiplying two integer phases. -/
theorem addition_table : ∀ r d : Fin 13,
    within (scale * re (r.val+d.val) - (re r.val*re d.val-im r.val*im d.val)) (3*scale) ∧
    within (scale * im (r.val+d.val) - (re r.val*im d.val+im r.val*re d.val)) (3*scale) := by
  decide +kernel

def correlation (r s : Nat) : Int := ((List.range 13).map fun k =>
  re (k*r)*re (k*s) + im (k*r)*im (k*s)).sum

set_option maxHeartbeats 0 in
/-- The squared norm of the integer phase transform has this Gram matrix.
Off-diagonal entries are small compared to the common diagonal scale. -/
theorem frame_table : ∀ r s : Fin 13,
    within (correlation r.val s.val - (if r = s then 13 * scale^2 else 0)) (26*scale) := by
  decide +kernel

def shiftEntry (r s d : Nat) : Int := ((List.range 13).map fun k =>
  (re (k*r)*re (k*s) + im (k*r)*im (k*s)) * re (k*d) +
  (re (k*r)*im (k*s) - im (k*r)*re (k*s)) * im (k*d)).sum

set_option maxHeartbeats 0 in
/-- Synthesis of all thirteen shifts from integer phases. This bound controls
the error in the original edge coordinates, including off-diagonal entries. -/
theorem shift_table : ∀ r s d : Fin 13, within
    (shiftEntry r.val s.val d.val - (if (r.val+d.val)%13 = s.val then 13*scale^3 else 0))
    (52*scale^2) := by decide +kernel

end Folkman.Solution.Phase
