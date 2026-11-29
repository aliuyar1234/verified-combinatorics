import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B236
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7552 : run (FastHost.check) 7552 4 = true := by decide +kernel
private theorem hosts7556 : run (FastHost.check) 7556 4 = true := by decide +kernel
private theorem hosts7560 : run (FastHost.check) 7560 4 = true := by decide +kernel
private theorem hosts7564 : run (FastHost.check) 7564 4 = true := by decide +kernel
private theorem hosts7568 : run (FastHost.check) 7568 4 = true := by decide +kernel
private theorem hosts7572 : run (FastHost.check) 7572 4 = true := by decide +kernel
private theorem hosts7576 : run (FastHost.check) 7576 4 = true := by decide +kernel
private theorem hosts7580 : run (FastHost.check) 7580 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7552 7584 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7552) (sound hosts7556)) (join (sound hosts7560) (sound hosts7564))) (join (join (sound hosts7568) (sound hosts7572)) (join (sound hosts7576) (sound hosts7580)))) : Span (FastHost.check) 7552 7584) i lo hi
end TuranK4Minus.ClassChecks7.B236
