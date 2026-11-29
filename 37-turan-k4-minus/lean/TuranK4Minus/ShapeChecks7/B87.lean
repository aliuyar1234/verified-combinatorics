import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B87
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8352 : run (FastFive.check .five) 8352 4 = true := by decide +kernel
private theorem five8356 : run (FastFive.check .five) 8356 4 = true := by decide +kernel
private theorem five8360 : run (FastFive.check .five) 8360 4 = true := by decide +kernel
private theorem five8364 : run (FastFive.check .five) 8364 4 = true := by decide +kernel
private theorem five8368 : run (FastFive.check .five) 8368 4 = true := by decide +kernel
private theorem five8372 : run (FastFive.check .five) 8372 4 = true := by decide +kernel
private theorem five8376 : run (FastFive.check .five) 8376 4 = true := by decide +kernel
private theorem five8380 : run (FastFive.check .five) 8380 4 = true := by decide +kernel
private theorem five8384 : run (FastFive.check .five) 8384 4 = true := by decide +kernel
private theorem five8388 : run (FastFive.check .five) 8388 4 = true := by decide +kernel
private theorem five8392 : run (FastFive.check .five) 8392 4 = true := by decide +kernel
private theorem five8396 : run (FastFive.check .five) 8396 4 = true := by decide +kernel
private theorem five8400 : run (FastFive.check .five) 8400 4 = true := by decide +kernel
private theorem five8404 : run (FastFive.check .five) 8404 4 = true := by decide +kernel
private theorem five8408 : run (FastFive.check .five) 8408 4 = true := by decide +kernel
private theorem five8412 : run (FastFive.check .five) 8412 4 = true := by decide +kernel
private theorem five8416 : run (FastFive.check .five) 8416 4 = true := by decide +kernel
private theorem five8420 : run (FastFive.check .five) 8420 4 = true := by decide +kernel
private theorem five8424 : run (FastFive.check .five) 8424 4 = true := by decide +kernel
private theorem five8428 : run (FastFive.check .five) 8428 4 = true := by decide +kernel
private theorem five8432 : run (FastFive.check .five) 8432 4 = true := by decide +kernel
private theorem five8436 : run (FastFive.check .five) 8436 4 = true := by decide +kernel
private theorem five8440 : run (FastFive.check .five) 8440 4 = true := by decide +kernel
private theorem five8444 : run (FastFive.check .five) 8444 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8352 8448 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8352) (join (sound five8356) (sound five8360))) (join (sound five8364) (join (sound five8368) (sound five8372)))) (join (join (sound five8376) (join (sound five8380) (sound five8384))) (join (sound five8388) (join (sound five8392) (sound five8396))))) (join (join (join (sound five8400) (join (sound five8404) (sound five8408))) (join (sound five8412) (join (sound five8416) (sound five8420)))) (join (join (sound five8424) (join (sound five8428) (sound five8432))) (join (sound five8436) (join (sound five8440) (sound five8444)))))) : Span (FastFive.check .five) 8352 8448) i lo hi
end TuranK4Minus.ShapeChecks7.B87
