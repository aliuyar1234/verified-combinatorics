import TuranK4Minus.ClassKernel7
import TuranK4Minus.JointData.One
import TuranK4Minus.JointData.Three
import TuranK4Minus.JointData.Five
import TuranK4Minus.JointData.Degree
import TuranK4Minus.JointData.Six
import TuranK4Minus.JointData.HostSix

namespace TuranK4Minus.StrongHost
open FlagBound Orders Layout7 Components Canon7 RouteFacts Check7 JointData

def score (k : Part) (j : Nat) := ScoreTable.signed (match k with
  | .one => One.score j | .three => Three.score j | .five => Five.score j | .degree => Degree.score j)

def four (i : Nat) := s [.one,.three,.five,.degree] fun k => s (List.range (width k)) fun g =>
  score k ((token (HostRoutes.routes i) k g) >>> 13)

def sixToken (i g : Nat) := (HostSix.routes i >>> (20*g)) &&& 1048575
def imageBits (i p : Nat) := ((Orbit.expanded i*Orbit.kernels p) >>> 1394) &&& 2199023255551

def oriented (i g : Nat) :=
  let u := sixToken i g
  let p := u &&& 8191
  let j := u >>> 13
  decide (p<5040) && decide (j<106) &&
    (vertex (asPerm p) (Fin.ofNat 7 g) == 6) &&
    ((imageBits i p &&& 1048575) == Six.mask j)

def poly (j m : Nat) := s (List.range 15) fun k =>
  if m.testBit (20+k) then ScoreTable.signed (Six.coeff (15*j+k)) else 0

def six (i g : Nat) :=
  let u := sixToken i g
  poly (u >>> 13) (imageBits i (u &&& 8191))

def check (i : Nat) :=
  (List.range 7).all (oriented i) && decide (four i + s (List.range 7) (six i) ≤ 0)

theorem image_eq (i : Fin 8157) (p : Fin 5040) :
    imageBits i p = Orbit.image p (Orbit.host i) := by
  have h := Orbit.kernel_image p.isLt i.isLt
  change PackedPermutation.middle (Orbit.expanded i*Orbit.kernels p) = _ at h
  unfold imageBits
  rw [show 2199023255551=2^41-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  exact h

end TuranK4Minus.StrongHost
