import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B145
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4640 : run (FastHost.check) 4640 4 = true := by decide +kernel
private theorem hosts4644 : run (FastHost.check) 4644 4 = true := by decide +kernel
private theorem hosts4648 : run (FastHost.check) 4648 4 = true := by decide +kernel
private theorem hosts4652 : run (FastHost.check) 4652 4 = true := by decide +kernel
private theorem hosts4656 : run (FastHost.check) 4656 4 = true := by decide +kernel
private theorem hosts4660 : run (FastHost.check) 4660 4 = true := by decide +kernel
private theorem hosts4664 : run (FastHost.check) 4664 4 = true := by decide +kernel
private theorem hosts4668 : run (FastHost.check) 4668 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4640 4672 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4640) (sound hosts4644)) (join (sound hosts4648) (sound hosts4652))) (join (join (sound hosts4656) (sound hosts4660)) (join (sound hosts4664) (sound hosts4668)))) : Span (FastHost.check) 4640 4672) i lo hi
end TuranK4Minus.ClassChecks7.B145
