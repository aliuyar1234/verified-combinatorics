import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B232
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7424 : run (FastHost.check) 7424 4 = true := by decide +kernel
private theorem hosts7428 : run (FastHost.check) 7428 4 = true := by decide +kernel
private theorem hosts7432 : run (FastHost.check) 7432 4 = true := by decide +kernel
private theorem hosts7436 : run (FastHost.check) 7436 4 = true := by decide +kernel
private theorem hosts7440 : run (FastHost.check) 7440 4 = true := by decide +kernel
private theorem hosts7444 : run (FastHost.check) 7444 4 = true := by decide +kernel
private theorem hosts7448 : run (FastHost.check) 7448 4 = true := by decide +kernel
private theorem hosts7452 : run (FastHost.check) 7452 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7424 7456 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7424) (sound hosts7428)) (join (sound hosts7432) (sound hosts7436))) (join (join (sound hosts7440) (sound hosts7444)) (join (sound hosts7448) (sound hosts7452)))) : Span (FastHost.check) 7424 7456) i lo hi
end TuranK4Minus.ClassChecks7.B232
