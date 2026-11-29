import TuranK4Minus.ClassChecks7
import TuranK4Minus.ShapeChecks7
import TuranK4Minus.ActiveChecks7

namespace TuranK4Minus.Record7

theorem checked : Target_Turan_K4Minus 28688848221 100000000000 := by
  apply DegreeRecord.of_host_scores
  intro i
  apply Check7.host_sound i (ClassChecks7.hosts i (Nat.zero_le _) i.isLt)
  intro k j hj
  apply Check7.fast_shape k j _ (fun m hm => ActiveChecks7.active m (Nat.zero_le _) hm)
  cases k with
  | one => exact ShapeChecks7.one j (Nat.zero_le _) hj
  | three => exact ShapeChecks7.three j (Nat.zero_le _) hj
  | five => exact ShapeChecks7.five j (Nat.zero_le _) hj
  | degree => exact ShapeChecks7.degree j (Nat.zero_le _) hj

end TuranK4Minus.Record7
