import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B243
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7776 : run (FastHost.check) 7776 4 = true := by decide +kernel
private theorem hosts7780 : run (FastHost.check) 7780 4 = true := by decide +kernel
private theorem hosts7784 : run (FastHost.check) 7784 4 = true := by decide +kernel
private theorem hosts7788 : run (FastHost.check) 7788 4 = true := by decide +kernel
private theorem hosts7792 : run (FastHost.check) 7792 4 = true := by decide +kernel
private theorem hosts7796 : run (FastHost.check) 7796 4 = true := by decide +kernel
private theorem hosts7800 : run (FastHost.check) 7800 4 = true := by decide +kernel
private theorem hosts7804 : run (FastHost.check) 7804 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7776 7808 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7776) (sound hosts7780)) (join (sound hosts7784) (sound hosts7788))) (join (join (sound hosts7792) (sound hosts7796)) (join (sound hosts7800) (sound hosts7804)))) : Span (FastHost.check) 7776 7808) i lo hi
end TuranK4Minus.ClassChecks7.B243
