import AharoniBerger.Defs
import Std

namespace AharoniBerger.Left

/-- In increasing vertex order, the left endpoints occupied by this colour. -/
def shapeRow (shape : List Nat) (c : Fin n) : List Nat :=
  (List.range shape.length).filter fun j => shape[j]!.testBit c.val

/-- All choices of right endpoints over these indexed left incidences have a rainbow. -/
def ShapeGood (n m : Nat) (shape : List Nat) : Prop :=
  ∀ (R : Nat) (r : Fin n → Fin m → Fin R), (∀ c a b, a ≠ b → r c a ≠ r c b) →
    ∃ pick : Fin n → Fin m, ∀ a b, a ≠ b →
      (shapeRow shape a)[(pick a).val]! ≠ (shapeRow shape b)[(pick b).val]! ∧
      r a (pick a) ≠ r b (pick b)

end AharoniBerger.Left
