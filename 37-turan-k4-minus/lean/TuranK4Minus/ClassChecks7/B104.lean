import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B104
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3328 : run (FastHost.check) 3328 4 = true := by decide +kernel
private theorem hosts3332 : run (FastHost.check) 3332 4 = true := by decide +kernel
private theorem hosts3336 : run (FastHost.check) 3336 4 = true := by decide +kernel
private theorem hosts3340 : run (FastHost.check) 3340 4 = true := by decide +kernel
private theorem hosts3344 : run (FastHost.check) 3344 4 = true := by decide +kernel
private theorem hosts3348 : run (FastHost.check) 3348 4 = true := by decide +kernel
private theorem hosts3352 : run (FastHost.check) 3352 4 = true := by decide +kernel
private theorem hosts3356 : run (FastHost.check) 3356 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3328 3360 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3328) (sound hosts3332)) (join (sound hosts3336) (sound hosts3340))) (join (join (sound hosts3344) (sound hosts3348)) (join (sound hosts3352) (sound hosts3356)))) : Span (FastHost.check) 3328 3360) i lo hi
end TuranK4Minus.ClassChecks7.B104
