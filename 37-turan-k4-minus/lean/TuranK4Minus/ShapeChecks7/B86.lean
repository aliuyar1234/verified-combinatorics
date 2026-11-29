import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B86
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8256 : run (FastFive.check .five) 8256 4 = true := by decide +kernel
private theorem five8260 : run (FastFive.check .five) 8260 4 = true := by decide +kernel
private theorem five8264 : run (FastFive.check .five) 8264 4 = true := by decide +kernel
private theorem five8268 : run (FastFive.check .five) 8268 4 = true := by decide +kernel
private theorem five8272 : run (FastFive.check .five) 8272 4 = true := by decide +kernel
private theorem five8276 : run (FastFive.check .five) 8276 4 = true := by decide +kernel
private theorem five8280 : run (FastFive.check .five) 8280 4 = true := by decide +kernel
private theorem five8284 : run (FastFive.check .five) 8284 4 = true := by decide +kernel
private theorem five8288 : run (FastFive.check .five) 8288 4 = true := by decide +kernel
private theorem five8292 : run (FastFive.check .five) 8292 4 = true := by decide +kernel
private theorem five8296 : run (FastFive.check .five) 8296 4 = true := by decide +kernel
private theorem five8300 : run (FastFive.check .five) 8300 4 = true := by decide +kernel
private theorem five8304 : run (FastFive.check .five) 8304 4 = true := by decide +kernel
private theorem five8308 : run (FastFive.check .five) 8308 4 = true := by decide +kernel
private theorem five8312 : run (FastFive.check .five) 8312 4 = true := by decide +kernel
private theorem five8316 : run (FastFive.check .five) 8316 4 = true := by decide +kernel
private theorem five8320 : run (FastFive.check .five) 8320 4 = true := by decide +kernel
private theorem five8324 : run (FastFive.check .five) 8324 4 = true := by decide +kernel
private theorem five8328 : run (FastFive.check .five) 8328 4 = true := by decide +kernel
private theorem five8332 : run (FastFive.check .five) 8332 4 = true := by decide +kernel
private theorem five8336 : run (FastFive.check .five) 8336 4 = true := by decide +kernel
private theorem five8340 : run (FastFive.check .five) 8340 4 = true := by decide +kernel
private theorem five8344 : run (FastFive.check .five) 8344 4 = true := by decide +kernel
private theorem five8348 : run (FastFive.check .five) 8348 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8256 8352 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8256) (join (sound five8260) (sound five8264))) (join (sound five8268) (join (sound five8272) (sound five8276)))) (join (join (sound five8280) (join (sound five8284) (sound five8288))) (join (sound five8292) (join (sound five8296) (sound five8300))))) (join (join (join (sound five8304) (join (sound five8308) (sound five8312))) (join (sound five8316) (join (sound five8320) (sound five8324)))) (join (join (sound five8328) (join (sound five8332) (sound five8336))) (join (sound five8340) (join (sound five8344) (sound five8348)))))) : Span (FastFive.check .five) 8256 8352) i lo hi
end TuranK4Minus.ShapeChecks7.B86
