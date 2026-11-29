import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B73
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7008 : run (FastFive.check .five) 7008 4 = true := by decide +kernel
private theorem five7012 : run (FastFive.check .five) 7012 4 = true := by decide +kernel
private theorem five7016 : run (FastFive.check .five) 7016 4 = true := by decide +kernel
private theorem five7020 : run (FastFive.check .five) 7020 4 = true := by decide +kernel
private theorem five7024 : run (FastFive.check .five) 7024 4 = true := by decide +kernel
private theorem five7028 : run (FastFive.check .five) 7028 4 = true := by decide +kernel
private theorem five7032 : run (FastFive.check .five) 7032 4 = true := by decide +kernel
private theorem five7036 : run (FastFive.check .five) 7036 4 = true := by decide +kernel
private theorem five7040 : run (FastFive.check .five) 7040 4 = true := by decide +kernel
private theorem five7044 : run (FastFive.check .five) 7044 4 = true := by decide +kernel
private theorem five7048 : run (FastFive.check .five) 7048 4 = true := by decide +kernel
private theorem five7052 : run (FastFive.check .five) 7052 4 = true := by decide +kernel
private theorem five7056 : run (FastFive.check .five) 7056 4 = true := by decide +kernel
private theorem five7060 : run (FastFive.check .five) 7060 4 = true := by decide +kernel
private theorem five7064 : run (FastFive.check .five) 7064 4 = true := by decide +kernel
private theorem five7068 : run (FastFive.check .five) 7068 4 = true := by decide +kernel
private theorem five7072 : run (FastFive.check .five) 7072 4 = true := by decide +kernel
private theorem five7076 : run (FastFive.check .five) 7076 4 = true := by decide +kernel
private theorem five7080 : run (FastFive.check .five) 7080 4 = true := by decide +kernel
private theorem five7084 : run (FastFive.check .five) 7084 4 = true := by decide +kernel
private theorem five7088 : run (FastFive.check .five) 7088 4 = true := by decide +kernel
private theorem five7092 : run (FastFive.check .five) 7092 4 = true := by decide +kernel
private theorem five7096 : run (FastFive.check .five) 7096 4 = true := by decide +kernel
private theorem five7100 : run (FastFive.check .five) 7100 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7008 7104 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7008) (join (sound five7012) (sound five7016))) (join (sound five7020) (join (sound five7024) (sound five7028)))) (join (join (sound five7032) (join (sound five7036) (sound five7040))) (join (sound five7044) (join (sound five7048) (sound five7052))))) (join (join (join (sound five7056) (join (sound five7060) (sound five7064))) (join (sound five7068) (join (sound five7072) (sound five7076)))) (join (join (sound five7080) (join (sound five7084) (sound five7088))) (join (sound five7092) (join (sound five7096) (sound five7100)))))) : Span (FastFive.check .five) 7008 7104) i lo hi
end TuranK4Minus.ShapeChecks7.B73
