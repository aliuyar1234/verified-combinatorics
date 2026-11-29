import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B11
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts352 : run (hostOK) 352 4 = true := by decide +kernel
private theorem hosts356 : run (hostOK) 356 4 = true := by decide +kernel
private theorem hosts360 : run (hostOK) 360 4 = true := by decide +kernel
private theorem hosts364 : run (hostOK) 364 4 = true := by decide +kernel
private theorem hosts368 : run (hostOK) 368 4 = true := by decide +kernel
private theorem hosts372 : run (hostOK) 372 4 = true := by decide +kernel
private theorem hosts376 : run (hostOK) 376 4 = true := by decide +kernel
private theorem hosts380 : run (hostOK) 380 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 352 384 := (join (join (join (sound hosts352) (sound hosts356)) (join (sound hosts360) (sound hosts364))) (join (join (sound hosts368) (sound hosts372)) (join (sound hosts376) (sound hosts380))))
end TuranK4Minus.ClassChecks7.B11
