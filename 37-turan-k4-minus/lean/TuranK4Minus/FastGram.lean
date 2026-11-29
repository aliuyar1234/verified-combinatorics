import TuranK4Minus.FastFive
import TuranK4Minus.FastGram.B3
import TuranK4Minus.FastGram.B4
import TuranK4Minus.FastGram.B5
import TuranK4Minus.FastGram.B6
import TuranK4Minus.FastGram.B7
import TuranK4Minus.FastGram.B8
import TuranK4Minus.FastGram.B9
import TuranK4Minus.FastGram.B10
import TuranK4Minus.FastGram.B11
import TuranK4Minus.FastGram.B12
import TuranK4Minus.FastGram.B13

namespace TuranK4Minus.FastGram
open Factors DegreeRecord Check7 FlagBound Components DotScore

def old : Nat → Nat → Int
  | 0, i => GramCache.B0.table.packed i
  | 1, i => GramCache.B1.table.packed i
  | 2, i => GramCache.B2.table.packed i
  | 3, i => GramCache.B3.table.packed i
  | 4, i => GramCache.B4.table.packed i
  | 5, i => GramCache.B5.table.packed i
  | 6, i => GramCache.B6.table.packed i
  | 7, i => GramCache.B7.table.packed i
  | 8, i => GramCache.B8.table.packed i
  | 9, i => GramCache.B9.table.packed i
  | 10, i => GramCache.B10.table.packed i
  | 11, i => GramCache.B11.table.packed i
  | 12, i => GramCache.B12.table.packed i
  | 13, i => GramCache.B13.table.packed i
  | _, _ => 0

def packed : Nat → Nat → Int
  | 0, i => GramCache.B0.table.packed i
  | 1, i => GramCache.B1.table.packed i
  | 2, i => GramCache.B2.table.packed i
  | 3, i => B3.packed i
  | 4, i => B4.packed i
  | 5, i => B5.packed i
  | 6, i => B6.packed i
  | 7, i => B7.packed i
  | 8, i => B8.packed i
  | 9, i => B9.packed i
  | 10, i => B10.packed i
  | 11, i => B11.packed i
  | 12, i => B12.packed i
  | 13, i => B13.packed i
  | _, _ => 0

theorem packed_eq (t i : Nat) (hi : i<dimensions[t]!) : packed t i = old t i := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => exact B3.eq_old i hi
  | 4 => exact B4.eq_old i hi
  | 5 => exact B5.eq_old i hi
  | 6 => exact B6.eq_old i hi
  | 7 => exact B7.eq_old i hi
  | 8 => exact B8.eq_old i hi
  | 9 => exact B9.eq_old i hi
  | 10 => exact B10.eq_old i hi
  | 11 => exact B11.eq_old i hi
  | 12 => exact B12.eq_old i hi
  | 13 => exact B13.eq_old i hi
  | k+14 => rfl

def dot (t a b : Nat) : Int :=
  if starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]! ∧
       starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]! then
    ((packed t (a-starts[t]!)) >>> (144*(dimensions[t]!-1-(b-starts[t]!)))) % PackedDot.base - PackedDot.bias
  else 0

theorem dot_eq (t a b : Nat) : dot t a b = packedLookup.dot t a b := by
  by_cases h : starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]! ∧
       starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]!
  · simp only [dot,packedLookup,h,ite_true]
    rw [packed_eq t _ (by omega)]
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | k+14 => rfl

  · simp only [dot,packedLookup,h,ite_false]

def term (ex : Nat) (e : Nat × Nat) :=
  let a := Factors.flag5 (((ex*Orbit.kernels e.1) >>> 1394) &&& 1048575)
  let b := Factors.flag5 (((ex*Orbit.kernels e.2) >>> 1394) &&& 1048575)
  (q : Int)*dot (FastFive.owner a) a b

def check (j : Nat) :=
  let t := table .five
  let m := t.mask j
  let ex := t.expanded j
  (ex == ImageGraph.expandedMask m) &&
    (2*s (FastFive.half (m &&& 1023)) (term ex) == ScoreTable.signed (t.score j))

theorem check_eq (j : Nat) : check j = fastShapeOK .five j := by
  rw [← FastFive.check_eq]
  have h (ex) : term ex = FastFive.pairTerm ex := by funext e; simp only [term,FastFive.pairTerm,dot_eq]
  simp only [check,FastFive.check,FastFive.eval,h]

end TuranK4Minus.FastGram
