import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B170
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5440 : run (FastHost.check) 5440 4 = true := by decide +kernel
private theorem hosts5444 : run (FastHost.check) 5444 4 = true := by decide +kernel
private theorem hosts5448 : run (FastHost.check) 5448 4 = true := by decide +kernel
private theorem hosts5452 : run (FastHost.check) 5452 4 = true := by decide +kernel
private theorem hosts5456 : run (FastHost.check) 5456 4 = true := by decide +kernel
private theorem hosts5460 : run (FastHost.check) 5460 4 = true := by decide +kernel
private theorem hosts5464 : run (FastHost.check) 5464 4 = true := by decide +kernel
private theorem hosts5468 : run (FastHost.check) 5468 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5440 5472 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5440) (sound hosts5444)) (join (sound hosts5448) (sound hosts5452))) (join (join (sound hosts5456) (sound hosts5460)) (join (sound hosts5464) (sound hosts5468)))) : Span (FastHost.check) 5440 5472) i lo hi
end TuranK4Minus.ClassChecks7.B170
