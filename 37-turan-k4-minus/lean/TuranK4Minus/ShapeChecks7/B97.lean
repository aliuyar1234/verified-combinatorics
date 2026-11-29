import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B97
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9312 : run (FastFive.check .five) 9312 4 = true := by decide +kernel
private theorem five9316 : run (FastFive.check .five) 9316 4 = true := by decide +kernel
private theorem five9320 : run (FastFive.check .five) 9320 4 = true := by decide +kernel
private theorem five9324 : run (FastFive.check .five) 9324 4 = true := by decide +kernel
private theorem five9328 : run (FastFive.check .five) 9328 4 = true := by decide +kernel
private theorem five9332 : run (FastFive.check .five) 9332 4 = true := by decide +kernel
private theorem five9336 : run (FastFive.check .five) 9336 4 = true := by decide +kernel
private theorem five9340 : run (FastFive.check .five) 9340 4 = true := by decide +kernel
private theorem five9344 : run (FastFive.check .five) 9344 4 = true := by decide +kernel
private theorem five9348 : run (FastFive.check .five) 9348 4 = true := by decide +kernel
private theorem five9352 : run (FastFive.check .five) 9352 4 = true := by decide +kernel
private theorem five9356 : run (FastFive.check .five) 9356 4 = true := by decide +kernel
private theorem five9360 : run (FastFive.check .five) 9360 4 = true := by decide +kernel
private theorem five9364 : run (FastFive.check .five) 9364 4 = true := by decide +kernel
private theorem five9368 : run (FastFive.check .five) 9368 4 = true := by decide +kernel
private theorem five9372 : run (FastFive.check .five) 9372 4 = true := by decide +kernel
private theorem five9376 : run (FastFive.check .five) 9376 4 = true := by decide +kernel
private theorem five9380 : run (FastFive.check .five) 9380 4 = true := by decide +kernel
private theorem five9384 : run (FastFive.check .five) 9384 4 = true := by decide +kernel
private theorem five9388 : run (FastFive.check .five) 9388 4 = true := by decide +kernel
private theorem five9392 : run (FastFive.check .five) 9392 4 = true := by decide +kernel
private theorem five9396 : run (FastFive.check .five) 9396 4 = true := by decide +kernel
private theorem five9400 : run (FastFive.check .five) 9400 4 = true := by decide +kernel
private theorem five9404 : run (FastFive.check .five) 9404 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9312 9408 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9312) (join (sound five9316) (sound five9320))) (join (sound five9324) (join (sound five9328) (sound five9332)))) (join (join (sound five9336) (join (sound five9340) (sound five9344))) (join (sound five9348) (join (sound five9352) (sound five9356))))) (join (join (join (sound five9360) (join (sound five9364) (sound five9368))) (join (sound five9372) (join (sound five9376) (sound five9380)))) (join (join (sound five9384) (join (sound five9388) (sound five9392))) (join (sound five9396) (join (sound five9400) (sound five9404)))))) : Span (FastFive.check .five) 9312 9408) i lo hi
end TuranK4Minus.ShapeChecks7.B97
