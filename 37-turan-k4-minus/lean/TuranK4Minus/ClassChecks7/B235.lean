import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B235
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7520 : run (FastHost.check) 7520 4 = true := by decide +kernel
private theorem hosts7524 : run (FastHost.check) 7524 4 = true := by decide +kernel
private theorem hosts7528 : run (FastHost.check) 7528 4 = true := by decide +kernel
private theorem hosts7532 : run (FastHost.check) 7532 4 = true := by decide +kernel
private theorem hosts7536 : run (FastHost.check) 7536 4 = true := by decide +kernel
private theorem hosts7540 : run (FastHost.check) 7540 4 = true := by decide +kernel
private theorem hosts7544 : run (FastHost.check) 7544 4 = true := by decide +kernel
private theorem hosts7548 : run (FastHost.check) 7548 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7520 7552 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7520) (sound hosts7524)) (join (sound hosts7528) (sound hosts7532))) (join (join (sound hosts7536) (sound hosts7540)) (join (sound hosts7544) (sound hosts7548)))) : Span (FastHost.check) 7520 7552) i lo hi
end TuranK4Minus.ClassChecks7.B235
