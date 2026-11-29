import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B205
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6560 : run (FastHost.check) 6560 4 = true := by decide +kernel
private theorem hosts6564 : run (FastHost.check) 6564 4 = true := by decide +kernel
private theorem hosts6568 : run (FastHost.check) 6568 4 = true := by decide +kernel
private theorem hosts6572 : run (FastHost.check) 6572 4 = true := by decide +kernel
private theorem hosts6576 : run (FastHost.check) 6576 4 = true := by decide +kernel
private theorem hosts6580 : run (FastHost.check) 6580 4 = true := by decide +kernel
private theorem hosts6584 : run (FastHost.check) 6584 4 = true := by decide +kernel
private theorem hosts6588 : run (FastHost.check) 6588 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6560 6592 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6560) (sound hosts6564)) (join (sound hosts6568) (sound hosts6572))) (join (join (sound hosts6576) (sound hosts6580)) (join (sound hosts6584) (sound hosts6588)))) : Span (FastHost.check) 6560 6592) i lo hi
end TuranK4Minus.ClassChecks7.B205
