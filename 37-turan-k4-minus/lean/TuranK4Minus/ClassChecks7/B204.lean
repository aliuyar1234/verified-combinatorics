import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B204
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6528 : run (FastHost.check) 6528 4 = true := by decide +kernel
private theorem hosts6532 : run (FastHost.check) 6532 4 = true := by decide +kernel
private theorem hosts6536 : run (FastHost.check) 6536 4 = true := by decide +kernel
private theorem hosts6540 : run (FastHost.check) 6540 4 = true := by decide +kernel
private theorem hosts6544 : run (FastHost.check) 6544 4 = true := by decide +kernel
private theorem hosts6548 : run (FastHost.check) 6548 4 = true := by decide +kernel
private theorem hosts6552 : run (FastHost.check) 6552 4 = true := by decide +kernel
private theorem hosts6556 : run (FastHost.check) 6556 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6528 6560 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6528) (sound hosts6532)) (join (sound hosts6536) (sound hosts6540))) (join (join (sound hosts6544) (sound hosts6548)) (join (sound hosts6552) (sound hosts6556)))) : Span (FastHost.check) 6528 6560) i lo hi
end TuranK4Minus.ClassChecks7.B204
