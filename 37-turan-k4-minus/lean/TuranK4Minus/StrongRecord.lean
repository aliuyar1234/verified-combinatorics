import TuranK4Minus.StrongGate
import TuranK4Minus.Record7
import TuranK4Minus.StrongChecks7
import TuranK4Minus.JointShapeChecks7
import TuranK4Minus.SixChecks7

namespace TuranK4Minus.StrongRecord
open FlagBound Layout7 Components Check7

private theorem oldHosts (i : Fin 8157) : hostOK i = true :=
  ClassChecks7.hosts i (Nat.zero_le _) i.isLt

private theorem oldShapes (k : Part) (j : Nat) (hj : j<(table k).count) : fastShapeOK k j=true := by
  cases k with
  | one => exact ShapeChecks7.one j (Nat.zero_le _) hj
  | three => exact ShapeChecks7.three j (Nat.zero_le _) hj
  | five => exact ShapeChecks7.five j (Nat.zero_le _) hj
  | degree => exact ShapeChecks7.degree j (Nat.zero_le _) hj

private theorem active (m : Nat) (hm : m<1024) : Active5.activityOK m=true :=
  ActiveChecks7.active m (Nat.zero_le _) hm

private theorem hosts (i : Fin 8157) : StrongHost.check i=true :=
  StrongChecks7.hosts i (Nat.zero_le _) i.isLt

private theorem shapes (k : Part) (j : Nat) (hj : j<(table k).count) : JointEval.check k j=true := by
  cases k with
  | one => exact JointShapeChecks7.one j (Nat.zero_le _) hj
  | three => exact JointShapeChecks7.three j (Nat.zero_le _) hj
  | five => exact JointShapeChecks7.five j (Nat.zero_le _) hj
  | degree => exact JointShapeChecks7.degree j (Nat.zero_le _) hj

private theorem roots (j : Nat) (hj : j<106) : SixEval.check j=true :=
  SixChecks7.roots j (Nat.zero_le _) hj

/-- The computed number on every catalog graph equals the complete semantic permutation sum. -/
theorem semantic_score_eq (i : Fin 8157) :
    CurvatureRecord.score JointBlocks.model.rows (Canon7.graph (Orbit.host i)) =
      StrongHost.four i + s (List.range 7) (StrongHost.six i) :=
  StrongGate.class_score_eq oldHosts oldShapes active hosts shapes roots i

theorem checked : Target_Turan_K4Minus 286799357 1000000000 :=
  StrongGate.checked oldHosts oldShapes active hosts shapes roots

end TuranK4Minus.StrongRecord
