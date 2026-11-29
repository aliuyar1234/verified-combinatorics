import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B229
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7328 : run (FastHost.check) 7328 4 = true := by decide +kernel
private theorem hosts7332 : run (FastHost.check) 7332 4 = true := by decide +kernel
private theorem hosts7336 : run (FastHost.check) 7336 4 = true := by decide +kernel
private theorem hosts7340 : run (FastHost.check) 7340 4 = true := by decide +kernel
private theorem hosts7344 : run (FastHost.check) 7344 4 = true := by decide +kernel
private theorem hosts7348 : run (FastHost.check) 7348 4 = true := by decide +kernel
private theorem hosts7352 : run (FastHost.check) 7352 4 = true := by decide +kernel
private theorem hosts7356 : run (FastHost.check) 7356 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7328 7360 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7328) (sound hosts7332)) (join (sound hosts7336) (sound hosts7340))) (join (join (sound hosts7344) (sound hosts7348)) (join (sound hosts7352) (sound hosts7356)))) : Span (FastHost.check) 7328 7360) i lo hi
end TuranK4Minus.ClassChecks7.B229
