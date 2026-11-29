import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B107
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3424 : run (FastHost.check) 3424 4 = true := by decide +kernel
private theorem hosts3428 : run (FastHost.check) 3428 4 = true := by decide +kernel
private theorem hosts3432 : run (FastHost.check) 3432 4 = true := by decide +kernel
private theorem hosts3436 : run (FastHost.check) 3436 4 = true := by decide +kernel
private theorem hosts3440 : run (FastHost.check) 3440 4 = true := by decide +kernel
private theorem hosts3444 : run (FastHost.check) 3444 4 = true := by decide +kernel
private theorem hosts3448 : run (FastHost.check) 3448 4 = true := by decide +kernel
private theorem hosts3452 : run (FastHost.check) 3452 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3424 3456 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3424) (sound hosts3428)) (join (sound hosts3432) (sound hosts3436))) (join (join (sound hosts3440) (sound hosts3444)) (join (sound hosts3448) (sound hosts3452)))) : Span (FastHost.check) 3424 3456) i lo hi
end TuranK4Minus.ClassChecks7.B107
