import TuranK4Minus.RouteFacts
import TuranK4Minus.Routes.OneShapes
import TuranK4Minus.Routes.ThreeShapes
import TuranK4Minus.Routes.FiveShapes
import TuranK4Minus.Routes.DegreeShapes
import TuranK4Minus.Routes.HostRoutes

namespace TuranK4Minus.Check7
open FlagBound Layout7 Components Group7 RouteFacts DotScore Canon7 Orders

structure ShapeTable where
  count : Nat
  mask : Nat → Nat
  expanded : Nat → Nat
  score : Nat → Nat

def table : Part → ShapeTable
  | .one => ⟨Shapes.One.count,Shapes.One.mask,Shapes.One.expanded,Shapes.One.score⟩
  | .three => ⟨Shapes.Three.count,Shapes.Three.mask,Shapes.Three.expanded,Shapes.Three.score⟩
  | .five => ⟨Shapes.Five.count,Shapes.Five.mask,Shapes.Five.expanded,Shapes.Five.score⟩
  | .degree => ⟨Shapes.Degree.count,Shapes.Degree.mask,Shapes.Degree.expanded,Shapes.Degree.score⟩

def offset : Part → Nat
  | .one => 0 | .three => 70 | .five => 175 | .degree => 196

def width : Part → Nat
  | .one => 70 | .three => 105 | .five | .degree => 21

def token (bits : Nat) (k : Part) (j : Nat) := (bits >>> (28*(offset k+j))) &&& 268435455

def routeOK (ex bits : Nat) (k : Part) (j : Nat) :=
  let v := token bits k j
  let p := v &&& 8191
  let u := v >>> 13
  decide (p<5040) && (classOf k.kind p == j) && decide (u < (table k).count) &&
    ((((ex*Orbit.kernels p) >>> 1394) &&& keep k) == (table k).mask u)

def routeValue (bits : Nat) (k : Part) (j : Nat) :=
  ScoreTable.signed ((table k).score ((token bits k j) >>> 13))

def hostOK (i : Nat) :=
  let ex := Orbit.expanded i
  let bits := HostRoutes.routes i
  let ks : List Part := [.one,.three,.five,.degree]
  ks.all (fun k => (List.range (width k)).all (routeOK ex bits k)) &&
  decide (s ks (fun k => s (List.range (width k)) (routeValue bits k)) ≤ 0)

end TuranK4Minus.Check7
