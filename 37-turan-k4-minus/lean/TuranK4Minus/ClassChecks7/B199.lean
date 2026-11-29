import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B199
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6368 : run (FastHost.check) 6368 4 = true := by decide +kernel
private theorem hosts6372 : run (FastHost.check) 6372 4 = true := by decide +kernel
private theorem hosts6376 : run (FastHost.check) 6376 4 = true := by decide +kernel
private theorem hosts6380 : run (FastHost.check) 6380 4 = true := by decide +kernel
private theorem hosts6384 : run (FastHost.check) 6384 4 = true := by decide +kernel
private theorem hosts6388 : run (FastHost.check) 6388 4 = true := by decide +kernel
private theorem hosts6392 : run (FastHost.check) 6392 4 = true := by decide +kernel
private theorem hosts6396 : run (FastHost.check) 6396 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6368 6400 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6368) (sound hosts6372)) (join (sound hosts6376) (sound hosts6380))) (join (join (sound hosts6384) (sound hosts6388)) (join (sound hosts6392) (sound hosts6396)))) : Span (FastHost.check) 6368 6400) i lo hi
end TuranK4Minus.ClassChecks7.B199
