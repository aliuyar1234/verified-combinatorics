import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B95
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9120 : run (FastFive.check .five) 9120 4 = true := by decide +kernel
private theorem five9124 : run (FastFive.check .five) 9124 4 = true := by decide +kernel
private theorem five9128 : run (FastFive.check .five) 9128 4 = true := by decide +kernel
private theorem five9132 : run (FastFive.check .five) 9132 4 = true := by decide +kernel
private theorem five9136 : run (FastFive.check .five) 9136 4 = true := by decide +kernel
private theorem five9140 : run (FastFive.check .five) 9140 4 = true := by decide +kernel
private theorem five9144 : run (FastFive.check .five) 9144 4 = true := by decide +kernel
private theorem five9148 : run (FastFive.check .five) 9148 4 = true := by decide +kernel
private theorem five9152 : run (FastFive.check .five) 9152 4 = true := by decide +kernel
private theorem five9156 : run (FastFive.check .five) 9156 4 = true := by decide +kernel
private theorem five9160 : run (FastFive.check .five) 9160 4 = true := by decide +kernel
private theorem five9164 : run (FastFive.check .five) 9164 4 = true := by decide +kernel
private theorem five9168 : run (FastFive.check .five) 9168 4 = true := by decide +kernel
private theorem five9172 : run (FastFive.check .five) 9172 4 = true := by decide +kernel
private theorem five9176 : run (FastFive.check .five) 9176 4 = true := by decide +kernel
private theorem five9180 : run (FastFive.check .five) 9180 4 = true := by decide +kernel
private theorem five9184 : run (FastFive.check .five) 9184 4 = true := by decide +kernel
private theorem five9188 : run (FastFive.check .five) 9188 4 = true := by decide +kernel
private theorem five9192 : run (FastFive.check .five) 9192 4 = true := by decide +kernel
private theorem five9196 : run (FastFive.check .five) 9196 4 = true := by decide +kernel
private theorem five9200 : run (FastFive.check .five) 9200 4 = true := by decide +kernel
private theorem five9204 : run (FastFive.check .five) 9204 4 = true := by decide +kernel
private theorem five9208 : run (FastFive.check .five) 9208 4 = true := by decide +kernel
private theorem five9212 : run (FastFive.check .five) 9212 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9120 9216 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9120) (join (sound five9124) (sound five9128))) (join (sound five9132) (join (sound five9136) (sound five9140)))) (join (join (sound five9144) (join (sound five9148) (sound five9152))) (join (sound five9156) (join (sound five9160) (sound five9164))))) (join (join (join (sound five9168) (join (sound five9172) (sound five9176))) (join (sound five9180) (join (sound five9184) (sound five9188)))) (join (join (sound five9192) (join (sound five9196) (sound five9200))) (join (sound five9204) (join (sound five9208) (sound five9212)))))) : Span (FastFive.check .five) 9120 9216) i lo hi
end TuranK4Minus.ShapeChecks7.B95
