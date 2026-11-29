import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B33
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3168 : run (FastFive.check .five) 3168 4 = true := by decide +kernel
private theorem five3172 : run (FastFive.check .five) 3172 4 = true := by decide +kernel
private theorem five3176 : run (FastFive.check .five) 3176 4 = true := by decide +kernel
private theorem five3180 : run (FastFive.check .five) 3180 4 = true := by decide +kernel
private theorem five3184 : run (FastFive.check .five) 3184 4 = true := by decide +kernel
private theorem five3188 : run (FastFive.check .five) 3188 4 = true := by decide +kernel
private theorem five3192 : run (FastFive.check .five) 3192 4 = true := by decide +kernel
private theorem five3196 : run (FastFive.check .five) 3196 4 = true := by decide +kernel
private theorem five3200 : run (FastFive.check .five) 3200 4 = true := by decide +kernel
private theorem five3204 : run (FastFive.check .five) 3204 4 = true := by decide +kernel
private theorem five3208 : run (FastFive.check .five) 3208 4 = true := by decide +kernel
private theorem five3212 : run (FastFive.check .five) 3212 4 = true := by decide +kernel
private theorem five3216 : run (FastFive.check .five) 3216 4 = true := by decide +kernel
private theorem five3220 : run (FastFive.check .five) 3220 4 = true := by decide +kernel
private theorem five3224 : run (FastFive.check .five) 3224 4 = true := by decide +kernel
private theorem five3228 : run (FastFive.check .five) 3228 4 = true := by decide +kernel
private theorem five3232 : run (FastFive.check .five) 3232 4 = true := by decide +kernel
private theorem five3236 : run (FastFive.check .five) 3236 4 = true := by decide +kernel
private theorem five3240 : run (FastFive.check .five) 3240 4 = true := by decide +kernel
private theorem five3244 : run (FastFive.check .five) 3244 4 = true := by decide +kernel
private theorem five3248 : run (FastFive.check .five) 3248 4 = true := by decide +kernel
private theorem five3252 : run (FastFive.check .five) 3252 4 = true := by decide +kernel
private theorem five3256 : run (FastFive.check .five) 3256 4 = true := by decide +kernel
private theorem five3260 : run (FastFive.check .five) 3260 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3168 3264 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3168) (join (sound five3172) (sound five3176))) (join (sound five3180) (join (sound five3184) (sound five3188)))) (join (join (sound five3192) (join (sound five3196) (sound five3200))) (join (sound five3204) (join (sound five3208) (sound five3212))))) (join (join (join (sound five3216) (join (sound five3220) (sound five3224))) (join (sound five3228) (join (sound five3232) (sound five3236)))) (join (join (sound five3240) (join (sound five3244) (sound five3248))) (join (sound five3252) (join (sound five3256) (sound five3260)))))) : Span (FastFive.check .five) 3168 3264) i lo hi
end TuranK4Minus.ShapeChecks7.B33
