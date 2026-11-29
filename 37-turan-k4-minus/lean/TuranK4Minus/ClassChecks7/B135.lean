import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B135
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4320 : run (FastHost.check) 4320 4 = true := by decide +kernel
private theorem hosts4324 : run (FastHost.check) 4324 4 = true := by decide +kernel
private theorem hosts4328 : run (FastHost.check) 4328 4 = true := by decide +kernel
private theorem hosts4332 : run (FastHost.check) 4332 4 = true := by decide +kernel
private theorem hosts4336 : run (FastHost.check) 4336 4 = true := by decide +kernel
private theorem hosts4340 : run (FastHost.check) 4340 4 = true := by decide +kernel
private theorem hosts4344 : run (FastHost.check) 4344 4 = true := by decide +kernel
private theorem hosts4348 : run (FastHost.check) 4348 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4320 4352 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4320) (sound hosts4324)) (join (sound hosts4328) (sound hosts4332))) (join (join (sound hosts4336) (sound hosts4340)) (join (sound hosts4344) (sound hosts4348)))) : Span (FastHost.check) 4320 4352) i lo hi
end TuranK4Minus.ClassChecks7.B135
