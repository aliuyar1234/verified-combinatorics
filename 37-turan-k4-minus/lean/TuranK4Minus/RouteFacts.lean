import TuranK4Minus.Routes.RouteData
import TuranK4Minus.Group7

namespace TuranK4Minus.RouteFacts
open Orders Layout7 Group7 Components Canon7
abbrev Entry := Layout × Nat × Nat
def bases' : Kind → Array Layout
  | .one => RouteData.bases1 | .three => RouteData.bases3 | .five => RouteData.bases5
def classOf : Kind → Nat → Nat
  | .one => RouteData.class1 | .three => RouteData.class3 | .five => RouteData.class5
def refs : Kind → List Entry
  | .one => RouteData.refs1 | .three => RouteData.refs3 | .five => RouteData.refs5

def keep : Part → Nat
  | .one => 18320785423 | .three => 7523540991 | .five => 1073741823 | .degree => 33285997567

def needA : Part → Nat
  | .one => 15 | .three => 1023 | .five => 1048575 | .degree => 3221226495
def needB : Part → Nat
  | .one => 15 | .three => 1023 | .five => 1048575 | .degree => 0

def swapTails (k : Kind) : Layout → Layout
  | [a,b,c,d,e,f,g] => match k with
    | .one => [a,e,f,g,b,c,d] | .three => [a,b,c,f,g,d,e] | .five => [a,b,c,d,e,g,f]
  | xs => xs

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem bases_eq (k : Kind) : (bases' k).toList = bases k := by cases k <;> decide +kernel
theorem reference (k : Kind) : ((refs k).map Prod.fst).Perm (expansions (parts k labels)) := by
  cases k <;> apply Layout7.same <;> decide +kernel

def asPerm (p : Nat) : Fin 5040 := ⟨p%5040,Nat.mod_lt _ (by decide)⟩

def refTest (k : Part) (e : Entry) :=
  e.1.map (vertex (asPerm e.2.1)) == labels &&
  (swapTails k.kind e.1).map (vertex (asPerm e.2.2)) == labels &&
  decide (e.2.1<5040) && decide (e.2.2<5040) &&
  (Orbit.image e.2.1 (keep k) &&& needA k == needA k) &&
  (Orbit.image e.2.2 (keep k) &&& needB k == needB k)

theorem refs_ok (k : Part) : (refs k.kind).all (refTest k) = true := by cases k <;> decide +kernel

def orientTest (k : Kind) (p : Nat) :=
  let b := (bases' k)[classOf k p]?.getD []
  decide (Equivalent (parts k (b.map (vertex (asPerm p)))) (parts k labels))

private theorem orientOne : GramCache.checkN 5040 (orientTest .one) = true := by decide +kernel
private theorem orientThree : GramCache.checkN 5040 (orientTest .three) = true := by decide +kernel
private theorem orientFive : GramCache.checkN 5040 (orientTest .five) = true := by decide +kernel

theorem orientation (k : Kind) (p : Nat) (hp : p<5040) :
    Equivalent (parts k (((bases' k)[classOf k p]?.getD []).map (vertex (asPerm p)))) (parts k labels) := by
  apply of_decide_eq_true
  change orientTest k p = true
  apply GramCache.checkN_spec _ p hp
  cases k
  · exact orientOne
  · exact orientThree
  · exact orientFive

end TuranK4Minus.RouteFacts
