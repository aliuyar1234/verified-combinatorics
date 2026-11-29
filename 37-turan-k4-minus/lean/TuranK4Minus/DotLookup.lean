import TuranK4Minus.DotScore
import TuranK4Minus.GramTables.B0
import TuranK4Minus.GramTables.B1
import TuranK4Minus.GramTables.B2
import TuranK4Minus.GramTables.B3
import TuranK4Minus.GramTables.B4
import TuranK4Minus.GramTables.B5
import TuranK4Minus.GramTables.B6
import TuranK4Minus.GramTables.B7
import TuranK4Minus.GramTables.B8
import TuranK4Minus.GramTables.B9
import TuranK4Minus.GramTables.B10
import TuranK4Minus.GramTables.B11
import TuranK4Minus.GramTables.B12
import TuranK4Minus.GramTables.B13

namespace TuranK4Minus.DotScore
open FlagBound Factors DegreeRecord GramCache

private def packed : Nat → Nat → Int
  | 0, i => B0.table.packed i
  | 1, i => B1.table.packed i
  | 2, i => B2.table.packed i
  | 3, i => B3.table.packed i
  | 4, i => B4.table.packed i
  | 5, i => B5.table.packed i
  | 6, i => B6.table.packed i
  | 7, i => B7.table.packed i
  | 8, i => B8.table.packed i
  | 9, i => B9.table.packed i
  | 10, i => B10.table.packed i
  | 11, i => B11.table.packed i
  | 12, i => B12.table.packed i
  | 13, i => B13.table.packed i
  | _, _ => 0

private theorem cache_eq (t : Nat) (ht : t<14) (i j : Nat)
    (hi : i<dimensions[t]!) (hj : j<dimensions[t]!) :
    PackedDot.digit (packed t i) dimensions[t]! j =
      s (List.range dimensions[t]!) (fun k => coefficient t i k * coefficient t j k) := by
  match t with
  | 0 => exact B0.entry i j hi hj
  | 1 => exact B1.entry i j hi hj
  | 2 => exact B2.entry i j hi hj
  | 3 => exact B3.entry i j hi hj
  | 4 => exact B4.entry i j hi hj
  | 5 => exact B5.entry i j hi hj
  | 6 => exact B6.entry i j hi hj
  | 7 => exact B7.entry i j hi hj
  | 8 => exact B8.entry i j hi hj
  | 9 => exact B9.entry i j hi hj
  | 10 => exact B10.entry i j hi hj
  | 11 => exact B11.entry i j hi hj
  | 12 => exact B12.entry i j hi hj
  | 13 => exact B13.entry i j hi hj
  | k+14 => omega

private def fastDigit (v : Int) (n j : Nat) :=
  (v >>> (144*(n-1-j))) % PackedDot.base - PackedDot.bias

private theorem fastDigit_eq (v : Int) (n j : Nat) :
    fastDigit v n j = PackedDot.digit v n j := by
  simp only [fastDigit,PackedDot.digit,Int.shiftRight_eq_div_pow,Int.natCast_pow,Int.pow_mul,PackedDot.base]; rfl

def packedLookup : Lookup where
  dot t a b :=
    if starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]! ∧
       starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]! then
      fastDigit (packed t (a-starts[t]!)) dimensions[t]! (b-starts[t]!)
    else 0
  eq_sum t ht a b := by
    by_cases ha : starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]!
    · by_cases hb : starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]!
      · rw [ite_eq_left ⟨ha.1,ha.2,hb⟩,fastDigit_eq,cache_eq t ht _ _ (by omega) (by omega)]
        simp only [coefficient,Nat.add_sub_of_le ha.1,Nat.add_sub_of_le hb.1]
      · have off (j) : value t j b = 0 := by simp [value,hb]
        simp [hb,off,s_const]
    · have off (j) : value t j a = 0 := by simp [value,ha]
      have h : ¬(starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]! ∧
          starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]!) := fun e => ha ⟨e.1,e.2.1⟩
      simp [h,off,s_const]

end TuranK4Minus.DotScore
