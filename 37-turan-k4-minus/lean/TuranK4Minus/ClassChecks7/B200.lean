import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B200
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6400 : run (FastHost.check) 6400 4 = true := by decide +kernel
private theorem hosts6404 : run (FastHost.check) 6404 4 = true := by decide +kernel
private theorem hosts6408 : run (FastHost.check) 6408 4 = true := by decide +kernel
private theorem hosts6412 : run (FastHost.check) 6412 4 = true := by decide +kernel
private theorem hosts6416 : run (FastHost.check) 6416 4 = true := by decide +kernel
private theorem hosts6420 : run (FastHost.check) 6420 4 = true := by decide +kernel
private theorem hosts6424 : run (FastHost.check) 6424 4 = true := by decide +kernel
private theorem hosts6428 : run (FastHost.check) 6428 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6400 6432 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6400) (sound hosts6404)) (join (sound hosts6408) (sound hosts6412))) (join (join (sound hosts6416) (sound hosts6420)) (join (sound hosts6424) (sound hosts6428)))) : Span (FastHost.check) 6400 6432) i lo hi
end TuranK4Minus.ClassChecks7.B200
