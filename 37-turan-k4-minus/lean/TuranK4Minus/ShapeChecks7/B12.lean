import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B12
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1152 : run (FastFive.check .five) 1152 4 = true := by decide +kernel
private theorem five1156 : run (FastFive.check .five) 1156 4 = true := by decide +kernel
private theorem five1160 : run (FastFive.check .five) 1160 4 = true := by decide +kernel
private theorem five1164 : run (FastFive.check .five) 1164 4 = true := by decide +kernel
private theorem five1168 : run (FastFive.check .five) 1168 4 = true := by decide +kernel
private theorem five1172 : run (FastFive.check .five) 1172 4 = true := by decide +kernel
private theorem five1176 : run (FastFive.check .five) 1176 4 = true := by decide +kernel
private theorem five1180 : run (FastFive.check .five) 1180 4 = true := by decide +kernel
private theorem five1184 : run (FastFive.check .five) 1184 4 = true := by decide +kernel
private theorem five1188 : run (FastFive.check .five) 1188 4 = true := by decide +kernel
private theorem five1192 : run (FastFive.check .five) 1192 4 = true := by decide +kernel
private theorem five1196 : run (FastFive.check .five) 1196 4 = true := by decide +kernel
private theorem five1200 : run (FastFive.check .five) 1200 4 = true := by decide +kernel
private theorem five1204 : run (FastFive.check .five) 1204 4 = true := by decide +kernel
private theorem five1208 : run (FastFive.check .five) 1208 4 = true := by decide +kernel
private theorem five1212 : run (FastFive.check .five) 1212 4 = true := by decide +kernel
private theorem five1216 : run (FastFive.check .five) 1216 4 = true := by decide +kernel
private theorem five1220 : run (FastFive.check .five) 1220 4 = true := by decide +kernel
private theorem five1224 : run (FastFive.check .five) 1224 4 = true := by decide +kernel
private theorem five1228 : run (FastFive.check .five) 1228 4 = true := by decide +kernel
private theorem five1232 : run (FastFive.check .five) 1232 4 = true := by decide +kernel
private theorem five1236 : run (FastFive.check .five) 1236 4 = true := by decide +kernel
private theorem five1240 : run (FastFive.check .five) 1240 4 = true := by decide +kernel
private theorem five1244 : run (FastFive.check .five) 1244 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1152 1248 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1152) (join (sound five1156) (sound five1160))) (join (sound five1164) (join (sound five1168) (sound five1172)))) (join (join (sound five1176) (join (sound five1180) (sound five1184))) (join (sound five1188) (join (sound five1192) (sound five1196))))) (join (join (join (sound five1200) (join (sound five1204) (sound five1208))) (join (sound five1212) (join (sound five1216) (sound five1220)))) (join (join (sound five1224) (join (sound five1228) (sound five1232))) (join (sound five1236) (join (sound five1240) (sound five1244)))))) : Span (FastFive.check .five) 1152 1248) i lo hi
end TuranK4Minus.ShapeChecks7.B12
