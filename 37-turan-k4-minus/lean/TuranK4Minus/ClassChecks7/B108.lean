import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B108
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3456 : run (FastHost.check) 3456 4 = true := by decide +kernel
private theorem hosts3460 : run (FastHost.check) 3460 4 = true := by decide +kernel
private theorem hosts3464 : run (FastHost.check) 3464 4 = true := by decide +kernel
private theorem hosts3468 : run (FastHost.check) 3468 4 = true := by decide +kernel
private theorem hosts3472 : run (FastHost.check) 3472 4 = true := by decide +kernel
private theorem hosts3476 : run (FastHost.check) 3476 4 = true := by decide +kernel
private theorem hosts3480 : run (FastHost.check) 3480 4 = true := by decide +kernel
private theorem hosts3484 : run (FastHost.check) 3484 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3456 3488 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3456) (sound hosts3460)) (join (sound hosts3464) (sound hosts3468))) (join (join (sound hosts3472) (sound hosts3476)) (join (sound hosts3480) (sound hosts3484)))) : Span (FastHost.check) 3456 3488) i lo hi
end TuranK4Minus.ClassChecks7.B108
