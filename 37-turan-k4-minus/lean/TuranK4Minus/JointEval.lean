import TuranK4Minus.JointBlocks
import TuranK4Minus.StrongHost

namespace TuranK4Minus.JointEval
open Check7 FlagBound Layout7 Components RouteFacts DotScore CurvatureRecord
open JointData.Roots (p q D)

def number (k : Part) (a b : Nat) : Int :=
  match k with
  | .one => JointBlocks.value .one (Factors.flag1 a) (Factors.flag1 b)
  | .three => JointBlocks.value .three (Factors.flag3 a) (Factors.flag3 b) +
      ((if a.testBit 0 then (Q0 : Int) else 0) - (P0 : Int))
  | .five => JointBlocks.value .five (Factors.flag5 a) (Factors.flag5 b)
  | .degree =>
    let e0 : Int := if a.testBit 30 then 1 else 0
    let e1 : Int := if a.testBit 31 then 1 else 0
    ((2*q*D : Nat) : Int)*degAt (a &&& 1023)*(e0-e1) +
      ((2*D*floorAt (a &&& 1023) : Nat) : Int)*((q : Int)*e0-p) +
      ((2*q*(D/100000000)*ceilingAt (a &&& 1023) : Nat) : Int)*(28688849-100000000*e0)

def item (k : Part) (ex : Nat) (e : Nat × Nat) :=
  number k (((ex*Orbit.kernels e.1) >>> 1394) &&& needA k)
           (((ex*Orbit.kernels e.2) >>> 1394) &&& needB k)

def evaluate (k : Part) (m ex : Nat) :=
  match k with
  | .five => 2*s (FastFive.half (m &&& 1023)) (item .five ex)
  | _ => s (refs k.kind) (fun e => item k ex e.2)

def check (k : Part) (j : Nat) :=
  evaluate k ((table k).mask j) ((table k).expanded j) == StrongHost.score k j

end TuranK4Minus.JointEval
