import TuranK4Minus.Check7
import TuranK4Minus.Active5

namespace TuranK4Minus.Check7
open Components

def fastShapeOK (k : Part) (j : Nat) :=
  let t := table k
  let m := t.mask j
  let ex := t.expanded j
  let score := match k with
    | .five => Active5.eval m ex
    | _ => RouteEval.evaluate k ex
  (ex == ImageGraph.expandedMask m) && (score == ScoreTable.signed (t.score j))

theorem fast_shape (k : Part) (j : Nat) (ok : fastShapeOK k j = true)
    (active : ∀ m, m<1024 → Active5.activityOK m = true) : shapeOK k j = true := by
  cases k with
  | one | three | degree => exact ok
  | five =>
    simp only [fastShapeOK,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [shapeOK,Bool.and_eq_true,beq_iff_eq]
    refine ⟨ok.1,?_⟩
    let m := (table .five).mask j
    have low : m &&& 1023 < 1024 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have eq := Active5.correct m (active _ low)
    rw [← ok.1] at eq
    exact eq.symm.trans ok.2

end TuranK4Minus.Check7
