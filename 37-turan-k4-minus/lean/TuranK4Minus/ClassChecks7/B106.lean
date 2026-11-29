import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B106
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3392 : run (FastHost.check) 3392 4 = true := by decide +kernel
private theorem hosts3396 : run (FastHost.check) 3396 4 = true := by decide +kernel
private theorem hosts3400 : run (FastHost.check) 3400 4 = true := by decide +kernel
private theorem hosts3404 : run (FastHost.check) 3404 4 = true := by decide +kernel
private theorem hosts3408 : run (FastHost.check) 3408 4 = true := by decide +kernel
private theorem hosts3412 : run (FastHost.check) 3412 4 = true := by decide +kernel
private theorem hosts3416 : run (FastHost.check) 3416 4 = true := by decide +kernel
private theorem hosts3420 : run (FastHost.check) 3420 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3392 3424 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3392) (sound hosts3396)) (join (sound hosts3400) (sound hosts3404))) (join (join (sound hosts3408) (sound hosts3412)) (join (sound hosts3416) (sound hosts3420)))) : Span (FastHost.check) 3392 3424) i lo hi
end TuranK4Minus.ClassChecks7.B106
