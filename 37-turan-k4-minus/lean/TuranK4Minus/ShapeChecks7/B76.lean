import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B76
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7296 : run (FastFive.check .five) 7296 4 = true := by decide +kernel
private theorem five7300 : run (FastFive.check .five) 7300 4 = true := by decide +kernel
private theorem five7304 : run (FastFive.check .five) 7304 4 = true := by decide +kernel
private theorem five7308 : run (FastFive.check .five) 7308 4 = true := by decide +kernel
private theorem five7312 : run (FastFive.check .five) 7312 4 = true := by decide +kernel
private theorem five7316 : run (FastFive.check .five) 7316 4 = true := by decide +kernel
private theorem five7320 : run (FastFive.check .five) 7320 4 = true := by decide +kernel
private theorem five7324 : run (FastFive.check .five) 7324 4 = true := by decide +kernel
private theorem five7328 : run (FastFive.check .five) 7328 4 = true := by decide +kernel
private theorem five7332 : run (FastFive.check .five) 7332 4 = true := by decide +kernel
private theorem five7336 : run (FastFive.check .five) 7336 4 = true := by decide +kernel
private theorem five7340 : run (FastFive.check .five) 7340 4 = true := by decide +kernel
private theorem five7344 : run (FastFive.check .five) 7344 4 = true := by decide +kernel
private theorem five7348 : run (FastFive.check .five) 7348 4 = true := by decide +kernel
private theorem five7352 : run (FastFive.check .five) 7352 4 = true := by decide +kernel
private theorem five7356 : run (FastFive.check .five) 7356 4 = true := by decide +kernel
private theorem five7360 : run (FastFive.check .five) 7360 4 = true := by decide +kernel
private theorem five7364 : run (FastFive.check .five) 7364 4 = true := by decide +kernel
private theorem five7368 : run (FastFive.check .five) 7368 4 = true := by decide +kernel
private theorem five7372 : run (FastFive.check .five) 7372 4 = true := by decide +kernel
private theorem five7376 : run (FastFive.check .five) 7376 4 = true := by decide +kernel
private theorem five7380 : run (FastFive.check .five) 7380 4 = true := by decide +kernel
private theorem five7384 : run (FastFive.check .five) 7384 4 = true := by decide +kernel
private theorem five7388 : run (FastFive.check .five) 7388 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7296 7392 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7296) (join (sound five7300) (sound five7304))) (join (sound five7308) (join (sound five7312) (sound five7316)))) (join (join (sound five7320) (join (sound five7324) (sound five7328))) (join (sound five7332) (join (sound five7336) (sound five7340))))) (join (join (join (sound five7344) (join (sound five7348) (sound five7352))) (join (sound five7356) (join (sound five7360) (sound five7364)))) (join (join (sound five7368) (join (sound five7372) (sound five7376))) (join (sound five7380) (join (sound five7384) (sound five7388)))))) : Span (FastFive.check .five) 7296 7392) i lo hi
end TuranK4Minus.ShapeChecks7.B76
