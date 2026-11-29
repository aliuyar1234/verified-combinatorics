import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B198
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6336 : run (FastHost.check) 6336 4 = true := by decide +kernel
private theorem hosts6340 : run (FastHost.check) 6340 4 = true := by decide +kernel
private theorem hosts6344 : run (FastHost.check) 6344 4 = true := by decide +kernel
private theorem hosts6348 : run (FastHost.check) 6348 4 = true := by decide +kernel
private theorem hosts6352 : run (FastHost.check) 6352 4 = true := by decide +kernel
private theorem hosts6356 : run (FastHost.check) 6356 4 = true := by decide +kernel
private theorem hosts6360 : run (FastHost.check) 6360 4 = true := by decide +kernel
private theorem hosts6364 : run (FastHost.check) 6364 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6336 6368 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6336) (sound hosts6340)) (join (sound hosts6344) (sound hosts6348))) (join (join (sound hosts6352) (sound hosts6356)) (join (sound hosts6360) (sound hosts6364)))) : Span (FastHost.check) 6336 6368) i lo hi
end TuranK4Minus.ClassChecks7.B198
