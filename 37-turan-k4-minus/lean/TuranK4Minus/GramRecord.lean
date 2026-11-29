import TuranK4Minus.FlagBound
import TuranK4Minus.OrbitBasis
import TuranK4Minus.FactorData

namespace TuranK4Minus.GramRecord
open FlagBound
open Factors

/-- The colex bit mask on the flag's vertices; only distinct triples enter. -/
def flagMask (k count : Nat) [NeZero k] (H : Hypergraph3 k) :=
  ((List.range count).map fun j =>
    if H.edge (Fin.ofNat k (Orbit.a j)) (Fin.ofNat k (Orbit.b j)) (Fin.ofNat k (Orbit.c j))
    then 1 <<< j else 0).sum

def value (t column id : Nat) : Int :=
  if starts[t]! ≤ id ∧ id < starts[t]! + dimensions[t]! then
    ScoreTable.signed ((packed id >>> (29*column)) &&& 536870911)
  else 0

def factorRow (t j : Nat) : Row :=
  if t = 0 then .one (fun H => value t j (flag1 (flagMask 4 4 H)))
  else if t < 3 then .three (fun H => value t j (flag3 (flagMask 5 10 H)))
  else .five (fun H => value t j (flag5 (flagMask 6 20 H)))

def rows : List (Nat × Row) :=
  (List.range 14).flatMap fun t => (List.range dimensions[t]!).map fun j =>
    (ScoreTable.weights[t]!,factorRow t j)

def scaledP : Nat := 28688849 * 10^16
def scaledQ : Nat := 100000000 * 10^16

end TuranK4Minus.GramRecord
