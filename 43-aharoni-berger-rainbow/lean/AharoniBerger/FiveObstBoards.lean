import AharoniBerger.LeftDefs
import AharoniBerger.FourMixed
import AharoniBerger.ShapeEnum

namespace AharoniBerger.FiveObstBoards

open Left (shapeRow enumerateShapes)

/-- The possible left-support masks of four padded rows of five slots. -/
def padShapes := enumerateShapes 35 (List.range 15 |>.map (·+1)) (fun _ : Fin 4 => 5)

/-- Remove the auxiliary slots from the three short rows. -/
def resRow (s : List Nat) (x z : Nat) (c : Fin 4) : List Nat :=
  match c with
  | 0 => (shapeRow s (0 : Fin 4)).erase z
  | 1 => (shapeRow s (1 : Fin 4)).erase x
  | 2 => (shapeRow s (2 : Fin 4)).erase z
  | 3 => shapeRow s (3 : Fin 4)

/-- Ten concrete left supports covering the case of two distinct short-row supports. -/
def terminals : List (List Nat) := [[11,13,14,15,15], [7,9,10,12,15,15], [7,9,9,14,14,15],
  [3,5,9,9,14,14,14], [7,7,9,9,10,12,14], [7,9,11,13,14,14],
  [7,9,10,13,14,15], [3,9,13,14,14,15], [3,11,13,13,14,14], [9,14,15,15,15]]

abbrev loc (s : List Nat) (c : Fin 4) (i : Fin m) : Nat := (shapeRow s c)[i.val]!

abbrev Free (x y : Nat) (a b : Fin R) : Prop := x ≠ y ∧ a ≠ b

/-- Every choice of right endpoints for this board gives a rainbow matching. -/
def Good (s : List Nat) : Prop := ∀ (R : Nat) (a b c : Fin 4 → Fin R) (d : Fin 5 → Fin R),
  Function.Injective a → Function.Injective b → Function.Injective c → Function.Injective d →
  ∃ i j k t, Free (loc s 0 i) (loc s 1 j) (a i) (b j) ∧
             Free (loc s 0 i) (loc s 2 k) (a i) (c k) ∧
             Free (loc s 0 i) (loc s 3 t) (a i) (d t) ∧
             Free (loc s 1 j) (loc s 2 k) (b j) (c k) ∧
             Free (loc s 1 j) (loc s 3 t) (b j) (d t) ∧
             Free (loc s 2 k) (loc s 3 t) (c k) (d t)

end AharoniBerger.FiveObstBoards
