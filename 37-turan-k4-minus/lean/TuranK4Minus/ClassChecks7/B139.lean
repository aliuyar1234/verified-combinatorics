import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B139
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4448 : run (FastHost.check) 4448 4 = true := by decide +kernel
private theorem hosts4452 : run (FastHost.check) 4452 4 = true := by decide +kernel
private theorem hosts4456 : run (FastHost.check) 4456 4 = true := by decide +kernel
private theorem hosts4460 : run (FastHost.check) 4460 4 = true := by decide +kernel
private theorem hosts4464 : run (FastHost.check) 4464 4 = true := by decide +kernel
private theorem hosts4468 : run (FastHost.check) 4468 4 = true := by decide +kernel
private theorem hosts4472 : run (FastHost.check) 4472 4 = true := by decide +kernel
private theorem hosts4476 : run (FastHost.check) 4476 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4448 4480 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4448) (sound hosts4452)) (join (sound hosts4456) (sound hosts4460))) (join (join (sound hosts4464) (sound hosts4468)) (join (sound hosts4472) (sound hosts4476)))) : Span (FastHost.check) 4448 4480) i lo hi
end TuranK4Minus.ClassChecks7.B139
