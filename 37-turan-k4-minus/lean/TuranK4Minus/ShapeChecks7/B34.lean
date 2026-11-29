import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B34
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3264 : run (FastFive.check .five) 3264 4 = true := by decide +kernel
private theorem five3268 : run (FastFive.check .five) 3268 4 = true := by decide +kernel
private theorem five3272 : run (FastFive.check .five) 3272 4 = true := by decide +kernel
private theorem five3276 : run (FastFive.check .five) 3276 4 = true := by decide +kernel
private theorem five3280 : run (FastFive.check .five) 3280 4 = true := by decide +kernel
private theorem five3284 : run (FastFive.check .five) 3284 4 = true := by decide +kernel
private theorem five3288 : run (FastFive.check .five) 3288 4 = true := by decide +kernel
private theorem five3292 : run (FastFive.check .five) 3292 4 = true := by decide +kernel
private theorem five3296 : run (FastFive.check .five) 3296 4 = true := by decide +kernel
private theorem five3300 : run (FastFive.check .five) 3300 4 = true := by decide +kernel
private theorem five3304 : run (FastFive.check .five) 3304 4 = true := by decide +kernel
private theorem five3308 : run (FastFive.check .five) 3308 4 = true := by decide +kernel
private theorem five3312 : run (FastFive.check .five) 3312 4 = true := by decide +kernel
private theorem five3316 : run (FastFive.check .five) 3316 4 = true := by decide +kernel
private theorem five3320 : run (FastFive.check .five) 3320 4 = true := by decide +kernel
private theorem five3324 : run (FastFive.check .five) 3324 4 = true := by decide +kernel
private theorem five3328 : run (FastFive.check .five) 3328 4 = true := by decide +kernel
private theorem five3332 : run (FastFive.check .five) 3332 4 = true := by decide +kernel
private theorem five3336 : run (FastFive.check .five) 3336 4 = true := by decide +kernel
private theorem five3340 : run (FastFive.check .five) 3340 4 = true := by decide +kernel
private theorem five3344 : run (FastFive.check .five) 3344 4 = true := by decide +kernel
private theorem five3348 : run (FastFive.check .five) 3348 4 = true := by decide +kernel
private theorem five3352 : run (FastFive.check .five) 3352 4 = true := by decide +kernel
private theorem five3356 : run (FastFive.check .five) 3356 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3264 3360 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3264) (join (sound five3268) (sound five3272))) (join (sound five3276) (join (sound five3280) (sound five3284)))) (join (join (sound five3288) (join (sound five3292) (sound five3296))) (join (sound five3300) (join (sound five3304) (sound five3308))))) (join (join (join (sound five3312) (join (sound five3316) (sound five3320))) (join (sound five3324) (join (sound five3328) (sound five3332)))) (join (join (sound five3336) (join (sound five3340) (sound five3344))) (join (sound five3348) (join (sound five3352) (sound five3356)))))) : Span (FastFive.check .five) 3264 3360) i lo hi
end TuranK4Minus.ShapeChecks7.B34
