import TuranK4Minus.CurvatureRecord
import TuranK4Minus.ImageGraph
import TuranK4Minus.JointData.Six
import TuranK4Minus.JointData.Orders
import TuranK4Minus.JointData.ActiveSix

namespace TuranK4Minus.SixEval
open FlagBound Orders Canon7 CurvatureRecord WeightedTransfer
open JointData.Roots (p q D)

abbrev Ref := List (Fin 7) × Nat

def vec (e : Ref) : Vector (Fin 7) 6 :=
  #v[e.1[0]?.getD 0,e.1[1]?.getD 0,e.1[2]?.getD 0,e.1[3]?.getD 0,e.1[4]?.getD 0,e.1[5]?.getD 0]

def rootMask (m : Nat) (e : Ref) :=
  ((ImageGraph.expandedMask m*Orbit.kernels e.2) >>> 1394) &&& 1048575

def activeOK (j : Nat) := JointData.ActiveSix.active j ==
  JointData.Orders.refs.filter (fun e => JointData.Roots.curve6 (rootMask (JointData.Six.mask j) e) != 0)

def basis (d : Direction) (e : Ref) (k : Nat) :=
  Move.energy (graph (1 <<< (20+k))) (vec e).get d.distribution 6

def lane (e : Ref) (root k : Nat) : Int :=
  -((q*D*curvAt 0 root : Nat) : Int)*basis .first e k +
  -((q*D*curvAt 1 root : Nat) : Int)*basis .second e k +
  -((q*D*curvAt 2 root : Nat) : Int)*basis .third e k

def coeffOK (j : Nat) := (List.range 15).all (fun k =>
  s (JointData.ActiveSix.active j) (fun e => lane e (rootMask (JointData.Six.mask j) e) k) ==
    ScoreTable.signed (JointData.Six.coeff (15*j+k)))

def check (j : Nat) := activeOK j && coeffOK j

end TuranK4Minus.SixEval
