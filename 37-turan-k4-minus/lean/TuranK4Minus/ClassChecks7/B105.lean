import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B105
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3360 : run (FastHost.check) 3360 4 = true := by decide +kernel
private theorem hosts3364 : run (FastHost.check) 3364 4 = true := by decide +kernel
private theorem hosts3368 : run (FastHost.check) 3368 4 = true := by decide +kernel
private theorem hosts3372 : run (FastHost.check) 3372 4 = true := by decide +kernel
private theorem hosts3376 : run (FastHost.check) 3376 4 = true := by decide +kernel
private theorem hosts3380 : run (FastHost.check) 3380 4 = true := by decide +kernel
private theorem hosts3384 : run (FastHost.check) 3384 4 = true := by decide +kernel
private theorem hosts3388 : run (FastHost.check) 3388 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3360 3392 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3360) (sound hosts3364)) (join (sound hosts3368) (sound hosts3372))) (join (join (sound hosts3376) (sound hosts3380)) (join (sound hosts3384) (sound hosts3388)))) : Span (FastHost.check) 3360 3392) i lo hi
end TuranK4Minus.ClassChecks7.B105
