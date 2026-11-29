import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B230
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7360 : run (FastHost.check) 7360 4 = true := by decide +kernel
private theorem hosts7364 : run (FastHost.check) 7364 4 = true := by decide +kernel
private theorem hosts7368 : run (FastHost.check) 7368 4 = true := by decide +kernel
private theorem hosts7372 : run (FastHost.check) 7372 4 = true := by decide +kernel
private theorem hosts7376 : run (FastHost.check) 7376 4 = true := by decide +kernel
private theorem hosts7380 : run (FastHost.check) 7380 4 = true := by decide +kernel
private theorem hosts7384 : run (FastHost.check) 7384 4 = true := by decide +kernel
private theorem hosts7388 : run (FastHost.check) 7388 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7360 7392 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7360) (sound hosts7364)) (join (sound hosts7368) (sound hosts7372))) (join (join (sound hosts7376) (sound hosts7380)) (join (sound hosts7384) (sound hosts7388)))) : Span (FastHost.check) 7360 7392) i lo hi
end TuranK4Minus.ClassChecks7.B230
